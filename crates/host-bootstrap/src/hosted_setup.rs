//! Apply the hosted setup and installation checks in the order selected by the host.
use vstd::prelude::*;

verus! {
pub trait Operations<S: Copy> {
    spec fn observations(&self) -> Seq<(S, u8)>;
    fn apply(&mut self, step: S) -> (status: u8)
        ensures final(self).observations() == old(self).observations().push((step, status));
}

pub open spec fn successful<S>(steps: Seq<S>, trace: Seq<(S,u8)>, start: int, n: int) -> bool {
    &&& 0 <= start && 0 <= n <= steps.len() && start+n <= trace.len()
    &&& forall|i:int| 0 <= i < n ==> #[trigger] trace[start+i] == (steps[i], 0u8)
}

/// The observable trace ends with the first failing step or all steps succeeded.
pub fn execute<S: Copy, T: Operations<S>>(steps: &[S], operations: &mut T) -> (status: u8)
    ensures ({
        let start = old(operations).observations().len() as int;
        let trace = final(operations).observations();
        let count = trace.len() - start;
        &&& trace.take(start) == old(operations).observations()
        &&& if status == 0 {
            count == steps.len() && successful(steps@, trace, start, count)
        } else {
            0 < count <= steps.len() && successful(steps@, trace, start, count-1)
                && trace.last() == (steps[count-1], status)
        }
    }),
{
    let ghost start = operations.observations().len() as int;
    let mut i = 0;
    while i < steps.len()
        invariant i <= steps.len(),
            operations.observations().take(start) == old(operations).observations(),
            operations.observations().len() == start+i,
            successful(steps@, operations.observations(), start, i as int),
        decreases steps.len()-i,
    {
        let ghost previous = operations.observations();
        let status = operations.apply(steps[i]);
        assert(operations.observations() == previous.push((steps@[i as int],status)));
        assert(operations.observations().take(start) =~= previous.take(start));
        assert(successful(steps@, operations.observations(), start, i as int));
        if status != 0 { return status; }
        i += 1;
    }
    0
}

#[derive(Clone, Copy)]
pub enum Setup { Prepare, PrepareUnique, Platform, LinuxPackages, Download, Checksum, Mode, Trust, Select, Install, Bind, Delegate, PublishDirectory, PublishBins }

pub fn setup_steps() -> (steps: [Setup;12])
    ensures steps[0] is Prepare, steps[1] is Platform, steps[2] is LinuxPackages,
        steps[3] is Download, steps[4] is Checksum, steps[5] is Mode, steps[6] is Trust,
        steps[7] is Select, steps[8] is Install, steps[9] is Bind, steps[10] is PublishDirectory,
        steps[11] is PublishBins,
{
    use self::Setup::*;
    [Prepare, Platform, LinuxPackages, Download, Checksum, Mode, Trust, Select, Install, Bind, PublishDirectory, PublishBins]
}

/// Hosts that own their installer keep the private mise directory alive for later steps.
pub fn delegated_steps() -> (steps: [Setup;9])
    ensures steps[0] is PrepareUnique, steps[1] is Platform, steps[2] is Download,
        steps[3] is Checksum, steps[4] is Mode, steps[5] is Trust, steps[6] is Delegate,
        steps[7] is PublishDirectory, steps[8] is PublishBins,
        steps.len() == 9,
{
    use self::Setup::*;
    [PrepareUnique, Platform, Download, Checksum, Mode, Trust, Delegate, PublishDirectory, PublishBins]
}

/// Registered link destinations must be direct children of the bin directory.
pub fn valid_name(name: &[u8]) -> (valid: bool)
    ensures valid == (name.len() > 0 && !(name.len() == 1 && name@[0] == 46)
        && !(name.len() == 2 && name@[0] == 46 && name@[1] == 46)
        && forall|i:int| 0 <= i < name.len() ==> name@[i] != 47),
{
    if name.len() == 0 || (name.len() == 1 && name[0] == 46)
        || (name.len() == 2 && name[0] == 46 && name[1] == 46) { return false; }
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len(), forall|j:int| 0 <= j < i ==> name@[j] != 47,
        decreases name.len()-i,
    {
        if name[i] == 47 { return false; }
        i += 1;
    }
    true
}

pub fn needs_package(expected: &[u8], installed: &[u8]) -> (needed: bool)
    ensures needed == (expected@ != installed@),
{
    !super::artifact_identity::equal_bytes(expected, installed)
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    //! Process and filesystem observations for the verified hosted step sequence.
    use super::{
        Operations, Setup, delegated_steps, execute, needs_package, setup_steps, valid_name,
    };
    use crate::{
        template::command_path_end,
        verified_bindings::{ci_mise_asset, ci_mise_digest, native_policy::shell_exit},
    };
    use serde::{Deserialize, de::DeserializeOwned};
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs::{self, File, OpenOptions},
        io::{self, Write},
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            process::ExitStatusExt,
        },
        path::{Path, PathBuf},
        process::{Command, ExitStatus, Stdio},
    };

    type Result<T> = std::result::Result<T, u8>;

    fn message(code: u8, reason: impl std::fmt::Display) -> u8 {
        eprintln!("{reason}");
        code
    }

    fn read<T: DeserializeOwned>(path: &Path) -> Result<T> {
        let bytes =
            fs::read(path).map_err(|e| message(1, format_args!("{}: {e}", path.display())))?;
        serde_json::from_slice(&bytes)
            .map_err(|e| message(1, format_args!("{}: {e}", path.display())))
    }

    #[derive(Clone, Copy)]
    enum Site {
        Bootstrap(usize),
        Check(usize),
    }
    use Site::{Bootstrap as At, Check as CheckAt};

    // Public sh callers consume the platform shell's diagnostics as well as its status.
    impl Site {
        fn error(self, code: u8, text: impl std::fmt::Display) -> u8 {
            let (default, line) = match self {
                At(line) => (".chrono-harness/ci/bootstrap.sh", line),
                CheckAt(line) => (".chrono-harness/check-installation.sh", line),
            };
            let entry = env::var_os("CHRONO_PUBLIC_SH_ENTRY").unwrap_or_else(|| default.into());
            let label = if cfg!(target_os = "macos") {
                "line "
            } else {
                ""
            };
            message(
                code,
                format_args!("{}: {label}{line}: {text}", entry.to_string_lossy()),
            )
        }
        fn variable(self, name: &str) -> u8 {
            if cfg!(target_os = "macos") {
                self.error(1, format_args!("{name}: unbound variable"))
            } else {
                self.error(2, format_args!("{name}: parameter not set"))
            }
        }
        fn redirect(self, path: &Path, error: io::Error) -> u8 {
            let text = error.to_string();
            let reason = text.split(" (os error ").next().unwrap_or(&text);
            if cfg!(target_os = "macos") {
                self.error(1, format_args!("{}: {reason}", path.display()))
            } else {
                self.error(
                    2,
                    format_args!("cannot create {}: {reason}", path.display()),
                )
            }
        }
        fn spawn_error(self, cmd: &Command, error: io::Error) -> u8 {
            let program = cmd.get_program().to_string_lossy();
            match error.kind() {
                io::ErrorKind::NotFound => {
                    let reason = if cfg!(target_os = "macos") {
                        "command not found"
                    } else {
                        "not found"
                    };
                    self.error(127, format_args!("{program}: {reason}"))
                }
                io::ErrorKind::PermissionDenied => {
                    self.error(126, format_args!("{program}: Permission denied"))
                }
                _ => self.error(1, format_args!("{program}: {error}")),
            }
        }
    }

    fn code(status: ExitStatus) -> u8 {
        shell_exit(status.code(), status.signal())
    }

    fn success(status: u8) -> Result<()> {
        match status {
            0 => Ok(()),
            other => Err(other),
        }
    }

    fn run(site: Site, cmd: &mut Command) -> Result<()> {
        let status = cmd.status().map_err(|e| site.spawn_error(cmd, e))?;
        success(code(status))
    }

    // Command substitution preserves output even when a shell conditional ignores the status.
    fn capture(site: Site, cmd: &mut Command) -> (OsString, u8) {
        match cmd
            .stdin(Stdio::inherit())
            .stderr(Stdio::inherit())
            .output()
        {
            Err(error) => (OsString::new(), site.spawn_error(cmd, error)),
            Ok(output) => {
                let mut text = output.stdout;
                text.truncate(command_path_end(&text));
                text.retain(|b| *b != 0);
                (OsString::from_vec(text), code(output.status))
            }
        }
    }

    fn required(site: Site, cmd: &mut Command) -> Result<OsString> {
        let (value, status) = capture(site, cmd);
        success(status)?;
        Ok(value)
    }

    fn command(name: &str, args: &[&str]) -> Command {
        let mut cmd = Command::new(name);
        cmd.args(args);
        cmd
    }

    fn append_paths(site: Site) -> Result<File> {
        let path = env::var_os("GITHUB_PATH").ok_or_else(|| site.variable("GITHUB_PATH"))?;
        OpenOptions::new()
            .append(true)
            .create(true)
            .open(&path)
            .map_err(|e| site.redirect(Path::new(&path), e))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Packages {
        query_package: String,
        install_package: String,
        version: String,
        sources: Vec<String>,
    }

    #[derive(Default)]
    struct Hosted {
        package_request: PathBuf,
        installer: Option<PathBuf>,
        stage: PathBuf,
        asset: &'static str,
        config: OsString,
        search_path: OsString,
        programs: Vec<OsString>,
    }

    const BIN: &str = ".chrono-harness/bin";

    impl Hosted {
        fn site(&self, registered: usize, delegated: usize) -> Site {
            At(if self.installer.is_some() {
                delegated
            } else {
                registered
            })
        }

        fn runner_temp(&self) -> Result<OsString> {
            env::var_os("RUNNER_TEMP")
                .filter(|dir| !dir.is_empty())
                .ok_or_else(|| {
                    self.site(7, 5).error(
                        if cfg!(target_os = "macos") { 1 } else { 2 },
                        "RUNNER_TEMP: missing Actions temporary directory",
                    )
                })
        }

        fn manager(&self, args: &[&str]) -> Command {
            let mut cmd = command("mise", args);
            cmd.env("PATH", &self.search_path);
            cmd
        }

        fn packages(&self) -> Result<()> {
            if self.asset != "linux-x64" {
                return Ok(());
            }
            let uv = required(
                At(18),
                command(
                    "jq",
                    &[
                        "-r",
                        r#".tools[] | select(.id == "uv") | .expected_version | split(" ")[1]"#,
                    ],
                )
                .arg(&self.config),
            )?;
            if !uv.is_empty() {
                let mut version = OsString::from("uv==");
                version.push(uv);
                run(
                    At(20),
                    command("pipx", &["install", "--force"]).arg(version),
                )?;
                run(
                    At(21),
                    command("pipx", &["environment", "--value", "PIPX_BIN_DIR"])
                        .stdout(append_paths(At(21))?),
                )?;
            }
            let packages: Packages = read(&self.package_request)?;
            let (installed, _) = capture(
                At(24),
                command("dpkg-query", &["-W", "-f=${Version}"]).arg(&packages.query_package),
            );
            if !needs_package(packages.version.as_bytes(), installed.as_bytes()) {
                return Ok(());
            }
            let list = self.stage.join("binutils.list");
            let mut file = File::create(&list).map_err(|e| At(26).redirect(&list, e))?;
            for line in &packages.sources {
                writeln!(file, "{line}").map_err(|e| message(1, e))?;
            }
            let mut sourcelist = OsString::from("Dir::Etc::sourcelist=");
            sourcelist.push(&list);
            let apt = || {
                let mut cmd = command("sudo", &["apt-get", "-o"]);
                cmd.arg(&sourcelist).args([
                    "-o",
                    "Dir::Etc::sourceparts=-",
                    "-o",
                    "APT::Get::List-Cleanup=false",
                    "-o",
                    "Acquire::Retries=2",
                ]);
                cmd
            };
            run(At(30), apt().arg("update"))?;
            run(
                At(31),
                apt()
                    .args(["install", "--yes", "--no-remove", "--no-install-recommends"])
                    .arg(format!("{}={}", packages.install_package, packages.version)),
            )
        }

        fn select(&mut self) -> Result<()> {
            if Path::new(BIN).is_symlink() {
                return Err(message(1, format_args!("Invalid tool directory: {BIN}")));
            }
            run(
                At(41),
                command("mkdir", &["-p", BIN]).env("PATH", &self.search_path),
            )?;
            let programs = required(
                At(42),
                command(
                    "jq",
                    &[
                        "-er",
                        r#".tools[].program | select(startswith(".chrono-harness/bin/"))"#,
                    ],
                )
                .arg(&self.config)
                .env("PATH", &self.search_path),
            )?;
            self.programs = programs
                .as_bytes()
                .split(|b| *b == b'\n')
                .map(|p| OsStr::from_bytes(p).to_owned())
                .collect();
            let mut diagnostics = command(
                "jq",
                &[
                    "-e",
                    r#".policy.execution_diagnostics == "chrono-log-stderr/v1""#,
                    ".chrono-harness/ci/check.json",
                ],
            );
            if run(
                At(43),
                diagnostics
                    .env("PATH", &self.search_path)
                    .stdout(Stdio::null()),
            )
            .is_ok()
            {
                self.programs
                    .push(format!("{BIN}/chrono-diagnostics").into());
            }
            Ok(())
        }

        fn install(&self) -> Result<()> {
            let mut cmd = self.manager(&["install", "rust"]);
            for program in &self.programs {
                let name = program
                    .as_bytes()
                    .strip_prefix(b".chrono-harness/bin/")
                    .unwrap_or(program.as_bytes());
                if !valid_name(name) {
                    return Err(message(
                        1,
                        format_args!("Invalid registered tool: {}", program.to_string_lossy()),
                    ));
                }
                if name != b"mise" {
                    let mut tool = OsString::from("http:");
                    tool.push(OsStr::from_bytes(name));
                    cmd.arg(tool);
                }
            }
            run(At(55), &mut cmd)
        }

        fn bind(&self) -> Result<()> {
            for program in &self.programs {
                let path = Path::new(program);
                let name = path.file_name().expect("validated registered basename");
                let installed = if name == "mise" {
                    self.stage.join("mise").into_os_string()
                } else {
                    required(At(58), self.manager(&["which"]).arg(name))?
                };
                if path.exists() && !path.is_symlink() {
                    return Err(message(
                        1,
                        format_args!("File occupies registered tool: {}", path.display()),
                    ));
                }
                run(
                    At(62),
                    command("ln", &["-sfn"])
                        .arg(installed)
                        .arg(path)
                        .env("PATH", &self.search_path),
                )?;
            }
            Ok(())
        }

        fn perform(&mut self, step: Setup) -> Result<()> {
            let mise = self.stage.join("mise");
            match step {
                Setup::Prepare => {
                    let mut directory = self.runner_temp()?;
                    directory.push("/chrono-mise");
                    self.stage = directory.into();
                    run(
                        At(8),
                        command("mkdir", &["-p", "-m", "700"]).arg(&self.stage),
                    )
                }
                Setup::PrepareUnique => {
                    let mut template = self.runner_temp()?;
                    template.push("/chrono-mise.XXXXXXXX");
                    self.stage =
                        required(At(5), Command::new("mktemp").arg("-d").arg(template))?.into();
                    Ok(())
                }
                Setup::Platform => {
                    let (system, _) = capture(self.site(9, 6), &mut command("uname", &["-s"]));
                    let (arch, _) = capture(self.site(9, 6), &mut command("uname", &["-m"]));
                    self.asset = ci_mise_asset(&format!(
                        "{}/{}",
                        system.to_string_lossy(),
                        arch.to_string_lossy()
                    ))
                    .ok_or_else(|| message(1, "Unsupported hosted platform"))?;
                    if self.installer.is_some() {
                        return Ok(());
                    }
                    let key = if self.asset == "linux-x64" {
                        "linux-x86_64"
                    } else {
                        "macos-aarch64"
                    };
                    self.config = required(
                        At(14),
                        &mut command(
                            "jq",
                            &[
                                "-er",
                                "--arg",
                                "platform",
                                key,
                                ".platforms[$platform]",
                                ".chrono-harness/config.json",
                            ],
                        ),
                    )?;
                    Ok(())
                }
                Setup::LinuxPackages => self.packages(),
                Setup::Download => {
                    let url = format!(
                        "https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-{}",
                        self.asset
                    );
                    run(
                        self.site(34, 11),
                        command(
                            "curl",
                            &[
                                "--fail",
                                "--silent",
                                "--show-error",
                                "--location",
                                &url,
                                "--output",
                            ],
                        )
                        .arg(mise),
                    )
                }
                Setup::Checksum => {
                    let digest = ci_mise_digest(self.asset).expect("supported manager asset");
                    let mut cmd = command("shasum", &["-a", "256", "-c", "-"]);
                    cmd.current_dir(&self.stage).stdin(Stdio::piped());
                    let mut child = cmd
                        .spawn()
                        .map_err(|e| self.site(35, 12).spawn_error(&cmd, e))?;
                    // As in the pipeline, the checksum reader determines the exit status.
                    let _ = writeln!(
                        child.stdin.take().expect("piped checksum input"),
                        "{digest}  mise"
                    );
                    success(code(child.wait().map_err(|e| message(1, e))?))
                }
                Setup::Mode => run(self.site(36, 13), command("chmod", &["700"]).arg(mise)),
                Setup::Trust => {
                    let path =
                        env::var_os("PATH").ok_or_else(|| self.site(37, 14).variable("PATH"))?;
                    self.search_path = self.stage.as_os_str().to_owned();
                    self.search_path.push(":");
                    self.search_path.push(path);
                    run(self.site(38, 15), &mut self.manager(&["trust"]))
                }
                Setup::Delegate => {
                    let script = self.installer.as_deref().expect("declared host installer");
                    run(
                        At(16),
                        Command::new("sh")
                            .arg(script)
                            .env("PATH", &self.search_path),
                    )
                }
                Setup::Select => self.select(),
                Setup::Install => self.install(),
                Setup::Bind => self.bind(),
                Setup::PublishDirectory => {
                    let mut file = append_paths(self.site(66, 17))?;
                    file.write_all(self.stage.as_os_str().as_bytes())
                        .and_then(|_| file.write_all(b"\n"))
                        .map_err(|e| message(1, e))
                }
                Setup::PublishBins => run(
                    self.site(67, 18),
                    self.manager(&["bin-paths"])
                        .stdout(append_paths(self.site(67, 18))?),
                ),
            }
        }
    }

    impl Operations<Setup> for Hosted {
        fn apply(&mut self, step: Setup) -> u8 {
            self.perform(step).err().unwrap_or(0)
        }
    }

    pub fn bootstrap(package_request: &Path) -> u8 {
        let mut setup = Hosted {
            package_request: package_request.to_owned(),
            ..Hosted::default()
        };
        execute(&setup_steps(), &mut setup)
    }

    pub fn delegate(script: &Path) -> u8 {
        let mut setup = Hosted {
            installer: Some(script.to_owned()),
            ..Hosted::default()
        };
        execute(&delegated_steps(), &mut setup)
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Installation {
        link: PathBuf,
        target: PathBuf,
        commands: Vec<CheckCommand>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct CheckCommand {
        program: String,
        args: Vec<String>,
        discard_stdout: bool,
    }

    impl Operations<usize> for Installation {
        fn apply(&mut self, index: usize) -> u8 {
            if index == 0 {
                let (target, _) = capture(CheckAt(3), Command::new("readlink").arg(&self.link));
                return u8::from(target != self.target.as_os_str());
            }
            let check = &self.commands[index - 1];
            let mut cmd = Command::new(&check.program);
            cmd.args(&check.args);
            if check.discard_stdout {
                cmd.stdout(Stdio::null());
            }
            run(CheckAt(index + 3), &mut cmd).err().unwrap_or(0)
        }
    }

    pub fn check(request: &Path) -> u8 {
        let mut installation: Installation = match read(request) {
            Ok(value) => value,
            Err(code) => return code,
        };
        let indices: Vec<_> = (0..=installation.commands.len()).collect();
        execute(&indices, &mut installation)
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{bootstrap, check, delegate};
