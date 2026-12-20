//! Apply the hosted setup and installation checks in the order selected by the host.
use vstd::prelude::*;

verus! {
pub fn success(status: u8) -> (out: Result<(), u8>)
    ensures out == if status == 0 { Ok(()) } else { Err(status) },
{
    if status == 0 { Ok(()) } else { Err(status) }
}

pub fn required_value<T>(value: T, status: u8) -> (out: Result<T, u8>)
    ensures out == if status == 0 { Ok(value) } else { Err(status) },
{
    success(status)?;
    Ok(value)
}

pub fn shell_failure(macos: bool) -> (code: u8)
    ensures code == if macos { 1u8 } else { 2u8 },
{ if macos { 1 } else { 2 } }

pub fn launch_failure(missing: bool, denied: bool) -> (code: u8)
    ensures code == if missing { 127u8 } else if denied { 126u8 } else { 1u8 },
{ if missing { 127 } else if denied { 126 } else { 1 } }

pub fn site_line(delegated: bool, normal: usize, delegated_line: usize) -> (line: usize)
    ensures line == if delegated { delegated_line } else { normal },
{ if delegated { delegated_line } else { normal } }

pub enum Install { Reject, Staged, Download }

pub fn install_source(name: &[u8]) -> (action: Install)
    ensures ({
        let child = child_name(name@);
        &&& (action is Reject) == !child
        &&& (action is Staged) == (child && name@ == b"mise"@)
        &&& (action is Download) == (child && name@ != b"mise"@)
    }),
{
    if !valid_name(name) { Install::Reject }
    else if super::artifact_identity::equal_bytes(name, b"mise") { Install::Staged }
    else { Install::Download }
}

/// A tool with an invalid name prevents installation, even after valid names.
pub fn plan_tools<'a>(names: &[&'a [u8]]) -> (plan: Result<Vec<Install>, usize>)
    ensures match plan {
        Ok(items) => items.len() == names.len()
            && forall|i: int| 0 <= i < items.len() ==> (
                !(#[trigger] items@[i] is Reject)
                && (items@[i] is Staged) == (names@[i]@ == b"mise"@)
                && child_name(names@[i]@)),
        Err(at) => at < names.len() && !child_name(names@[at as int]@)
            && forall|i: int| 0 <= i < at ==> child_name(#[trigger] names@[i]@),
    },
{
    let mut plan = Vec::new();
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(), plan.len() == i,
            forall|j: int| 0 <= j < i ==> child_name(#[trigger] names@[j]@),
            forall|j: int| 0 <= j < i ==> (
                !(#[trigger] plan@[j] is Reject)
                && (plan@[j] is Staged) == (names@[j]@ == b"mise"@)
                && child_name(names@[j]@)),
        decreases names.len() - i,
    {
        let action = install_source(names[i]);
        if let Install::Reject = action { return Err(i); }
        plan.push(action);
        i += 1;
    }
    Ok(plan)
}

pub open spec fn child_name(name: Seq<u8>) -> bool {
    name.len() > 0 && !(name.len() == 1 && name[0] == 46)
        && !(name.len() == 2 && name[0] == 46 && name[1] == 46)
        && forall|i:int| 0 <= i < name.len() ==> name[i] != 47
}

/// Symlinks can be relinked, but never replace a user's regular file.
pub fn can_bind<F: FnOnce() -> bool>(occupied: bool, is_link: F) -> (allowed: bool)
    requires occupied ==> is_link.requires(()),
    ensures !occupied ==> allowed, occupied ==> is_link.ensures((), allowed),
{
    !occupied || is_link()
}

pub enum LinkResult<T, E> { Lookup(E), Occupied(Ghost<T>), Attempt(Ghost<T>, Result<(),E>) }

pub fn bind_link<T, E, F: FnOnce() -> Result<T,E>, G: FnOnce() -> bool, H: FnOnce(T) -> Result<(),E>>(
    locate: F, available: G, link: H,
) -> (out: LinkResult<T,E>)
    requires locate.requires(()), available.requires(()), forall|p: T| link.requires((p,)),
    ensures match out {
        LinkResult::Lookup(error) => locate.ensures((), Err::<T,E>(error)),
        LinkResult::Occupied(p) => available.ensures((), false)
            && locate.ensures((), Ok::<T,E>(p@)),
        LinkResult::Attempt(p, result) => available.ensures((), true)
            && locate.ensures((), Ok::<T,E>(p@)) && link.ensures((p@,), result),
    },
{
    let installed = match locate() {
        Ok(path) => path,
        Err(error) => return LinkResult::Lookup(error),
    };
    if !available() { return LinkResult::Occupied(Ghost(installed)); }
    LinkResult::Attempt(Ghost(installed), link(installed))
}

pub fn link_status(target: &[u8], expected: &[u8]) -> (status: u8)
    ensures status == if target@ == expected@ { 0u8 } else { 1u8 },
{
    if super::artifact_identity::equal_bytes(target, expected) { 0 } else { 1 }
}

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
        Install, Operations, Setup, delegated_steps, execute, needs_package, setup_steps, success,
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

    // verus-boundary fc7ea380c245ec13f2ca3f83d688c7daed2c6b97e4ff271c5a8133c45300c157 Print the native shell diagnostic and return the supplied status.
    fn message(code: u8, reason: impl std::fmt::Display) -> u8 {
        eprintln!("{reason}");
        code
    }

    // verus-boundary 1cd9865f379e8971c11e5b50d310a4b1554a08d625bf00e715a9d250ca6f04d2 Read the setup request from disk and decode the native serde type.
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
        // verus-boundary 2a89fa6eb2012b9e053ecc809ed0d8e5a1dd113c982b333ab0a317683b3d4ddb Render the shell entry name, source position and OS diagnostic on stderr.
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
        // verus-boundary 7a70b6e53a8bf92d4f802945f0719f09028b6ff53693b7c9410105134dc1d092 Format an unset shell variable using the verified shell_failure status.
        fn variable(self, name: &str) -> u8 {
            let macos = cfg!(target_os = "macos");
            let reason = if macos {
                "unbound variable"
            } else {
                "parameter not set"
            };
            self.error(
                super::shell_failure(macos),
                format_args!("{name}: {reason}"),
            )
        }
        // verus-boundary cb4ce2fbbcd641dfa565d9273f3d574bdd3a77e6768c61c3efb313e239e6097d Format a file redirection error using the verified shell_failure status.
        fn redirect(self, path: &Path, error: io::Error) -> u8 {
            let code = super::shell_failure(cfg!(target_os = "macos"));
            let text = error.to_string();
            let reason = text.split(" (os error ").next().unwrap_or(&text);
            if cfg!(target_os = "macos") {
                self.error(code, format_args!("{}: {reason}", path.display()))
            } else {
                self.error(
                    code,
                    format_args!("cannot create {}: {reason}", path.display()),
                )
            }
        }
        // verus-boundary 3c5dac816ae26b19ac9a054f602c1919d9c7481ec07f8bbc760551a7110d5f62 Translate OS error kinds for launch_failure and print the shell diagnostic.
        fn spawn_error(self, cmd: &Command, error: io::Error) -> u8 {
            let program = cmd.get_program().to_string_lossy();
            let code = super::launch_failure(
                error.kind() == io::ErrorKind::NotFound,
                error.kind() == io::ErrorKind::PermissionDenied,
            );
            match error.kind() {
                io::ErrorKind::NotFound => {
                    let reason = if cfg!(target_os = "macos") {
                        "command not found"
                    } else {
                        "not found"
                    };
                    self.error(code, format_args!("{program}: {reason}"))
                }
                io::ErrorKind::PermissionDenied => {
                    self.error(code, format_args!("{program}: Permission denied"))
                }
                _ => self.error(code, format_args!("{program}: {error}")),
            }
        }
    }

    // verus-boundary 6e5b969e2f23907716ca37154a84d6ed10c1b173fb52e9d8d7f251de07a075a1 Extract code and Unix signal from ExitStatus for shell_exit.
    fn code(status: ExitStatus) -> u8 {
        shell_exit(status.code(), status.signal())
    }

    // verus-boundary 82abfb3804ccce07497468233f2e1234ca699dd4431fa216f6fd9ede8b08ed10 Run the native command and convert its status using shell_exit and success.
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

    // verus-boundary 213035737adacc430e537318c195f785defa5e130d7dedd6567fa2645c09dd5d Pass native command substitution bytes and status to required_value.
    fn required(site: Site, cmd: &mut Command) -> Result<OsString> {
        let (value, status) = capture(site, cmd);
        super::required_value(value, status)
    }

    // verus-boundary b15546683cac53409e980b3ade8f6ccfaa7a3c7eb5458e9d9d1169f4cf38f6b1 Build a std::process::Command with the supplied argument vector.
    fn command(name: &str, args: &[&str]) -> Command {
        let mut cmd = Command::new(name);
        cmd.args(args);
        cmd
    }

    // verus-boundary 74da69eca9ad213e25d830aa42419cc12a774ca1c6cd3a5843f7be69fe63c48e Open GITHUB_PATH for appending and report shell variable or filesystem failures.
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
        // verus-boundary ede4bd1b302cc5a61f6a169ba0d33a4bf98dbb1ec22836482cc5aeba7661cc76 Read the optional installer from the native host and wrap the verified site_line.
        fn site(&self, registered: usize, delegated: usize) -> Site {
            At(super::site_line(
                self.installer.is_some(),
                registered,
                delegated,
            ))
        }

        // verus-boundary f1fcfb9b37de780544383e2e91c495e1154f5db006bd5c9f71470d34edaf0e5d Read RUNNER_TEMP and render the shell_failure diagnostic for a missing or empty value.
        fn runner_temp(&self) -> Result<OsString> {
            env::var_os("RUNNER_TEMP")
                .filter(|dir| !dir.is_empty())
                .ok_or_else(|| {
                    self.site(7, 5).error(
                        super::shell_failure(cfg!(target_os = "macos")),
                        "RUNNER_TEMP: missing Actions temporary directory",
                    )
                })
        }

        // verus-boundary abf5e650bd031f55058d9d6366104ac9244991ed4aca76c764580678093f9436 Configure the mise process with the selected native PATH.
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
                command("jq", &["-r", r#".tools[].id | select(. == "uv")"#]).arg(&self.config),
            )?;
            if !uv.is_empty() {
                run(At(20), &mut command("pipx", &["install", "--force", "uv"]))?;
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

        // verus-boundary 548aeeb98ec2ef0fd8227211475cd4a91861894b61c553d41c3b00d57a219367 Encode OS program names and issue the mise command for the verified plan_tools result.
        fn install(&self) -> Result<()> {
            let mut cmd = self.manager(&["install", "rust"]);
            let names: Vec<_> = self
                .programs
                .iter()
                .map(|program| {
                    let bytes = program.as_bytes();
                    bytes.strip_prefix(b".chrono-harness/bin/").unwrap_or(bytes)
                })
                .collect();
            let plan = super::plan_tools(&names).map_err(|index| {
                message(
                    1,
                    format_args!(
                        "Invalid registered tool: {}",
                        self.programs[index].to_string_lossy()
                    ),
                )
            })?;
            for (name, action) in names.into_iter().zip(plan) {
                if matches!(action, Install::Download) {
                    let mut tool = OsString::from("http:");
                    tool.push(OsStr::from_bytes(name));
                    cmd.arg(tool);
                }
            }
            run(At(55), &mut cmd)
        }

        // verus-boundary 2627961ee02ae350fe4d4a7efdb234d7040de79819a76c250e784e331f5fea33 Supply filesystem and manager observations to bind_link and invoke ln with the selected target.
        fn bind(&self) -> Result<()> {
            for program in &self.programs {
                let path = Path::new(program);
                let name = path.file_name().expect("validated registered basename");
                match super::bind_link(
                    || {
                        if matches!(super::install_source(name.as_bytes()), Install::Staged) {
                            Ok(self.stage.join("mise").into_os_string())
                        } else {
                            required(At(58), self.manager(&["which"]).arg(name))
                        }
                    },
                    || super::can_bind(path.exists(), || path.is_symlink()),
                    |installed| {
                        run(
                            At(62),
                            command("ln", &["-sfn"])
                                .arg(installed)
                                .arg(path)
                                .env("PATH", &self.search_path),
                        )
                    },
                ) {
                    super::LinkResult::Occupied(_) => {
                        return Err(message(
                            1,
                            format_args!("File occupies registered tool: {}", path.display()),
                        ));
                    }
                    super::LinkResult::Lookup(code) => return Err(code),
                    super::LinkResult::Attempt(_, result) => result?,
                }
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

    // verus-boundary ba78fdd6efc21d1cc8ea45f12686a2bd287aa3c7a8002a9a799a1706c101869a Initialize the native package path for execute with setup_steps.
    pub fn bootstrap(package_request: &Path) -> u8 {
        let mut setup = Hosted {
            package_request: package_request.to_owned(),
            ..Hosted::default()
        };
        execute(&setup_steps(), &mut setup)
    }

    // verus-boundary 6ccc3ed04ec3124dabc036dc1a910e7b870a4666baa7d2f69ba83a562ff557ea Initialize the native installer path for execute with delegated_steps.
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
                return super::link_status(target.as_bytes(), self.target.as_os_str().as_bytes());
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
