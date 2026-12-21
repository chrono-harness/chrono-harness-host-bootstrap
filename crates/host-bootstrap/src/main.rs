//! 本宿主原生 bootstrap 入口；原操作、两流和所有者阶段均由实际生产者发布。
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn begin_mode<E,C,P,M>(only:bool,declared:bool,capabilities:C,participate:P,missing:M)
    -> (out:Result<bool,E>)
    where C:FnOnce()->Result<(),E>,P:FnOnce()->Result<bool,E>,M:FnOnce()->E,
    requires capabilities.requires(()),participate.requires(()),missing.requires(()),
    ensures if !only {participate.ensures((),out)} else {
        (out.is_err() && capabilities.ensures((),Err::<(),E>(out->Err_0))) ||
        (capabilities.ensures((),Ok::<(),E>(())) && (if declared {out==Ok(false)}
            else {out.is_err() && missing.ensures((),out->Err_0)}))
    },
{
    if !only {return participate();}
    capabilities()?;
    if !declared {return Err(missing());}
    Ok(false)
}

pub fn build_if_needed<C,T,E,P,B>(participation: Result<bool,E>, config: C, previous: P, build: B)
    -> (out: Result<(),E>)
    where P: FnOnce(&C) -> Result<Option<T>,E>, B: FnOnce(C,Option<T>) -> Result<(),E>,
    requires previous.requires((&config,)), forall|owner:Option<T>| build.requires((config,owner)),
    ensures match participation {
        Err(error) => out == Err(error),
        Ok(true) => out == Ok(()),
        Ok(false) => (out.is_err() && previous.ensures((&config,),Err::<Option<T>,E>(out->Err_0)))
            || (exists|owner:Option<T>| #[trigger] previous.ensures((&config,),Ok::<Option<T>,E>(owner))
                && build.ensures((config,owner),out)),
    },
{
    if participation? { return Ok(()); }
    let owner = previous(&config)?;
    build(config,owner)
}

pub fn publish_stage<E,F: FnOnce() -> Result<(),E>>(built: Result<(),E>, stage: bool, emit: F)
    -> (out: Result<(),E>)
    requires emit.requires(()),
    ensures match built {
        Err(e) => out == Err(e),
        Ok(()) => if stage { emit.ensures((),out) } else { out == Ok(()) },
    },
{
    built?;
    if stage { emit()?; }
    Ok(())
}

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum BuildStep { Prerequisites, Select, Operations, Install(usize), Stage }

pub fn dispatch_step<C,E,P,S,O,I,A>(
    step: BuildStep, state: C, prerequisites: P, select: S, operations: O, install: I, stage: A,
) -> (out: Result<(),E>)
    where P: FnOnce(C) -> Result<(),E>, S: FnOnce(C) -> Result<(),E>,
        O: FnOnce(C) -> Result<(),E>, I: FnOnce(C,usize) -> Result<(),E>,
        A: FnOnce(C) -> Result<(),E>,
    requires prerequisites.requires((state,)), select.requires((state,)),
        operations.requires((state,)), stage.requires((state,)),
        forall|i:usize| install.requires((state,i)),
    ensures match step {
        BuildStep::Prerequisites => prerequisites.ensures((state,),out),
        BuildStep::Select => select.ensures((state,),out),
        BuildStep::Operations => operations.ensures((state,),out),
        BuildStep::Install(i) => install.ensures((state,i),out),
        BuildStep::Stage => stage.ensures((state,),out),
    },
{
    match step {
        BuildStep::Prerequisites => prerequisites(state),
        BuildStep::Select => select(state),
        BuildStep::Operations => operations(state),
        BuildStep::Install(i) => install(state,i),
        BuildStep::Stage => stage(state),
    }
}

pub fn build_steps(count:usize,stage:bool) -> (plan:Vec<BuildStep>)
    ensures plan.len()==3+count+(if stage {1int} else {0int}),
        plan@[0] is Prerequisites,plan@[1] is Select,plan@[2] is Operations,
        forall|i:int| 3<=i<3+count ==> #[trigger] plan@[i]==BuildStep::Install((i-3) as usize),
        stage ==> plan@.last() is Stage,
{
    let mut plan=vec![BuildStep::Prerequisites,BuildStep::Select,BuildStep::Operations];
    let mut i=0;
    while i<count
        invariant i<=count,plan.len()==3+i,
            plan@[0] is Prerequisites,plan@[1] is Select,plan@[2] is Operations,
            forall|j:int| 3<=j<3+i ==> #[trigger] plan@[j]==BuildStep::Install((j-3) as usize),
        decreases count-i,
    {
        plan.push(BuildStep::Install(i));
        i+=1;
    }
    if stage {plan.push(BuildStep::Stage);}
    plan
}

pub fn with_log<T,F:FnOnce()->T>(ready:bool,run:F) -> (out:Result<T,&'static str>)
    requires run.requires(()),
    ensures if ready {out.is_ok() && run.ensures((),out->Ok_0)}
        else {out==Err("chrono-diagnostics did not open the CLI log")},
{
    if !ready {return Err("chrono-diagnostics did not open the CLI log");}
    Ok(run())
}

pub fn log_host<'a>(count:usize,first:&'a str,third:&'a str) -> (out:Option<(usize,&'a str)>)
    ensures out==if count==3 && third@=="produce"@ {Some((0usize,third))}
        else if count==4 && (third@=="install"@ || third@=="verify"@) {Some((0usize,third))}
        else if count==3 && (first@=="construct-owner-stage"@ || first@=="compile"@) {Some((1usize,first))}
        else if count==2 {Some((0usize,"bootstrap"))} else {None},
        out.is_some() ==> out->Some_0.0<count,
{
    if count==3 && third=="produce" {return Some((0,third));}
    if count==4 && (third=="install" || third=="verify") {return Some((0,third));}
    if count==3 && (first=="construct-owner-stage" || first=="compile") {return Some((1,first));}
    if count==2 {Some((0,"bootstrap"))} else {None}
}

pub fn shared_command<T,E,I:FnOnce()->Result<T,E>,V:FnOnce()->Result<T,E>,U:FnOnce()->E>(
    command:&str,install:I,verify:V,unknown:U)->(out:Result<T,E>)
    requires install.requires(()),verify.requires(()),unknown.requires(()),
    ensures if command@=="install"@ {install.ensures((),out)}
        else if command@=="verify"@ {verify.ensures((),out)}
        else {out.is_err() && unknown.ensures((),out->Err_0)},
{
    if command=="install" {install()}
    else if command=="verify" {verify()}
    else {Err(unknown())}
}

#[derive(PartialEq, Eq)]
pub enum CargoCommand { Report, Original, Replay, Other }

/// Select the operation that owns Cargo evidence production or replay.
pub fn cargo_command(name: &str) -> (command: CargoCommand)
    ensures
        (command is Report) == (name@ == "collect-cargo-proof"@),
        (command is Original) == (name@ == "collect-cargo-proof-original"@),
        (command is Replay) == (name@ == "validate-cargo-proof-originals"@),
        (command is Other) == (name@ != "collect-cargo-proof"@
            && name@ != "collect-cargo-proof-original"@ && name@ != "validate-cargo-proof-originals"@),
{
    proof {
        reveal_strlit("collect-cargo-proof");
        reveal_strlit("collect-cargo-proof-original");
        reveal_strlit("validate-cargo-proof-originals");
    }
    if name == "collect-cargo-proof" { CargoCommand::Report }
    else if name == "collect-cargo-proof-original" { CargoCommand::Original }
    else if name == "validate-cargo-proof-originals" { CargoCommand::Replay }
    else { CargoCommand::Other }
}
}
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::{
    bindings,
    construction::{BuildFailure, Construction},
    download, lifecycle, owner, profile, proved_build, shared,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{io::Write, path::Path, process::ExitCode};

#[cfg(not(verus_keep_ghost))]
// verus-boundary badc62f72df4c5fd67816c5ba694a619a3d2036a9547233a9a54301814ca3998 Read SDK and host inputs, supply Construction methods to dispatch_step and emit the selected stage result under publish_stage.
fn bootstrap(host: &str, config: &str, stage_only: bool) -> Result<(), BuildFailure> {
    let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
    let environment = std::env::vars_os().collect();
    let native = bindings::native_platform()?;
    let loaded = profile::Loaded::read(&root, config, &native, &environment)?;
    let participation = begin_mode(
        stage_only,
        loaded.profile.owner_stage.is_some(),
        || owner::require_capabilities(&root, &environment).map_err(BuildFailure::from),
        || lifecycle::participate(&root, config, &loaded.profile, &native, &environment),
        || BuildFailure::from("owner stage declaration is missing"),
    );
    build_if_needed(
        participation,
        loaded,
        |loaded| {
            loaded
                .profile
                .owner_stage
                .as_ref()
                .map(|stage| {
                    owner::require_capabilities(&root, &environment)?;
                    owner::file_binding(&profile::path(
                        &root,
                        &stage.selected,
                        b".chrono-harness/bin/",
                    )?)
                })
                .transpose()
                .map_err(BuildFailure::from)
        },
        |loaded, previous| {
            let stage = previous.is_some();
            let mut construction = Construction::begin(&root, loaded, &environment)?;
            let mut stdout = std::io::stdout();
            let mut stderr = std::io::stderr();
            let outcome = build_steps(construction.profile.install.len(), stage)
                .into_iter()
                .try_for_each(|step| {
                    dispatch_step(
                        step,
                        (&mut construction, &mut stdout, &mut stderr),
                        |(build, out, err)| build.prerequisites(out, err),
                        |(build, _, _)| build.select(),
                        |(build, out, err)| build.operations_reusing_owner(&native, out, err),
                        |(build, _, _), i| {
                            let item = &build.profile.install[i];
                            let source = root.join(&item.source);
                            let destination = item.destination.clone();
                            build.install_tool(&source, &destination)
                        },
                        |(build, _, _)| {
                            build.stage_owner(
                                previous
                                    .as_ref()
                                    .ok_or("owner stage declaration is missing")?,
                            )
                        },
                    )
                });
            let published = construction.finish(outcome)?;
            eprintln!(
                "bootstrap original report: {}",
                published.original.display()
            );
            publish_stage(published.outcome, stage, || {
                let reference = published
                    .original
                    .strip_prefix(&root)
                    .map_err(|error| error.to_string())?
                    .to_str()
                    .ok_or("non UTF-8 owner original report")?;
                let digest = chrono_host_bootstrap::files::file_identity(&published.original)?.0;
                println!(
                    "chrono-owner-stage-result {}",
                    json!({"path":reference,"sha256":digest})
                );
                Ok(())
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 24a36e1340396ce130d7f9d20734a7035ea01305f26baf1e1976e5d01d46293d Decode native subcommands, run owner and Cargo operations and supply proof_root and publish_proof with receipt and stdout observations.
fn run() -> Result<(), BuildFailure> {
    let arguments: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|value| {
            value
                .into_string()
                .map_err(|_| BuildFailure::from("non UTF-8 bootstrap argument"))
        })
        .collect::<Result<_, _>>()?;
    let environment = std::env::vars_os().collect();
    let native = bindings::native_platform()?;
    if let Some((kind, output, sources)) =
        chrono_host_bootstrap::verified_cargo::owner_source_arguments(&arguments)
    {
        return proved_build::check_owner_sources(
            kind,
            Path::new(output),
            sources,
            chrono_host_bootstrap::compiler::compiler,
        )
        .map_err(|error| BuildFailure::from(format!("E_VERUS_COVERAGE: {error}")));
    }
    if let Some((manifest, original)) =
        chrono_host_bootstrap::verified_cargo::native_library_arguments(&arguments)
    {
        let stem =
            chrono_host_bootstrap::compiler::native_cargo_library(manifest, Path::new(original))
                .map_err(|error| BuildFailure::from(format!("E_VERUS_COVERAGE: {error}")))?;
        let mut stdout = std::io::stdout().lock();
        return stdout
            .write_all(&stem)
            .and_then(|()| stdout.write_all(b"\n"))
            .map_err(|error| BuildFailure::from(error.to_string()));
    }
    match arguments.as_slice() {
        [command] if command == "--help" || command == "--help=zh-CN" => {
            let guidance = if command == "--help=zh-CN" {
                include_str!("help.zh-CN.txt")
            } else {
                include_str!("help.txt")
            };
            let mut stdout = std::io::stdout().lock();
            write!(
                stdout,
                "chrono-host-bootstrap HOST CONFIG [produce | install SELECTED | verify SELECTED]\n\
                 chrono-host-bootstrap prepare-template [--template-repository OWNER/REPO]\n\
                 chrono-host-bootstrap original-report-v1\n\
                 chrono-host-bootstrap ci-install-tools-v1 TOOL[=FIXED_ENV] ...\n\
                 chrono-host-bootstrap ci-link-tools-v1 MISE TOOL[=FIXED_ENV] ...\n\
                 chrono-host-bootstrap native-scratch run PROGRAM [ARG ...] | maintain SECONDS\n\
                 chrono-host-bootstrap compile HOST CONFIG\n\
                 chrono-host-bootstrap check-compiler-sources native|proof OUTPUT SOURCE...\n\
                 {guidance}"
            )
            .and_then(|()| stdout.flush())
            .map_err(|error| BuildFailure::from(error.to_string()))
        }
        [command] if command == "--version" => {
            let mut stdout = std::io::stdout().lock();
            writeln!(
                stdout,
                "chrono-host-bootstrap {}",
                env!("CARGO_PKG_VERSION")
            )
            .and_then(|()| stdout.flush())
            .map_err(|error| BuildFailure::from(error.to_string()))
        }
        [
            command,
            directory,
            operation,
            tool,
            workspace,
            packages @ ..,
        ] if command == "run-cargo-proofs" => {
            let root = std::env::current_dir().map_err(|e| BuildFailure::from(e.to_string()))?;
            chrono_host_bootstrap::cargo_proofs::Build::new(
                &root, directory, operation, tool, workspace,
            )
            .and_then(|build| build.run(packages, &environment))
            .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")))
        }
        [
            command,
            directory,
            operation,
            tool,
            workspace,
            package,
            version,
            commit,
            manifest,
            sources @ ..,
        ] if matches!(
            cargo_command(command),
            CargoCommand::Report | CargoCommand::Original
        ) =>
        {
            let root = std::env::current_dir().map_err(|e| BuildFailure::from(e.to_string()))?;
            let contract = chrono_host_bootstrap::compiler::OutputContract {
                version: version.clone(),
                commit: commit.clone(),
            };
            let report = chrono_host_bootstrap::cargo_proofs::Build::new(
                &root, directory, operation, tool, workspace,
            )
            .and_then(|build| {
                if cargo_command(command) == CargoCommand::Original {
                    build.collect_original(package, &contract, manifest, sources)
                } else {
                    build.collect(package, &contract, manifest, sources)
                }
            })
            .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")))?;
            std::io::stdout()
                .lock()
                .write_all(report.as_bytes())
                .map_err(|e| BuildFailure::from(e.to_string()))
        }
        [command] if cargo_command(command) == CargoCommand::Replay => {
            let archive: chrono_host_bootstrap::cargo_proofs::Replay =
                serde_json::from_reader(std::io::stdin().lock())
                    .map_err(|e| BuildFailure::from(e.to_string()))?;
            let roots = archive
                .validate(chrono_host_bootstrap::compiler::proof_rows)
                .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")))?;
            serde_json::to_writer(std::io::stdout().lock(), &roots)
                .map_err(|e| BuildFailure::from(e.to_string()))
        }
        [command, directory, operation, verifier, source] if command == "run-compiler-proof" => {
            let root = std::env::current_dir().map_err(|e| BuildFailure::from(e.to_string()))?;
            chrono_host_bootstrap::owner_proof::Proof::new(
                &root,
                Path::new(directory),
                operation,
                verifier,
                source,
            )
            .and_then(|proof| proof.run(&environment))
            .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")))
        }
        [
            command,
            directory,
            operation,
            verifier,
            version,
            commit,
            sources @ ..,
        ] if command == "collect-compiler-proof" => {
            let source = chrono_host_bootstrap::owner_proof::proof_root(sources)
                .map_err(BuildFailure::from)?;
            let root = std::env::current_dir().map_err(|e| BuildFailure::from(e.to_string()))?;
            let contract = chrono_host_bootstrap::compiler::OutputContract {
                version: version.clone(),
                commit: commit.clone(),
            };
            let original = chrono_host_bootstrap::owner_proof::Proof::new(
                &root,
                Path::new(directory),
                operation,
                verifier,
                source,
            )
            .and_then(|proof| {
                proof.collect(
                    &contract,
                    sources,
                    chrono_host_bootstrap::compiler::compiler,
                )
            })
            .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")));
            chrono_host_bootstrap::owner_proof::publish_proof(original, |original| {
                std::io::stdout()
                    .lock()
                    .write_all(original.as_bytes())
                    .map_err(|e| BuildFailure::from(e.to_string()))
            })
        }
        [command, version, commit, report, output, sources @ ..]
            if command == "check-compiler-proof" =>
        {
            let contract = chrono_host_bootstrap::compiler::OutputContract {
                version: version.clone(),
                commit: commit.clone(),
            };
            let original = proved_build::check_owner_proof(
                &contract,
                Path::new(report),
                Path::new(output),
                sources,
                chrono_host_bootstrap::compiler::compiler,
            )
            .map_err(|error| BuildFailure::from(format!("E_VERUS_COVERAGE: {error}")))?;
            std::io::stdout()
                .lock()
                .write_all(original.as_bytes())
                .map_err(|error| BuildFailure::from(error.to_string()))
        }
        [command, host, config] if command == "compile" => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            proved_build::build(
                &root,
                config,
                &environment,
                &mut std::io::stdout(),
                &mut std::io::stderr(),
            )
        }
        [command, host, checksum, curl, headers, url] if command == "download" => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            let archive =
                download::prepare(&root, checksum, Path::new(curl), headers, url, &environment)?;
            println!(
                "{}",
                serde_json::to_string(&archive).map_err(|error| error.to_string())?
            );
            Ok(())
        }
        [host, config, command] if command == "produce" => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            shared::Shared::read(&root, config, &native)?.produce(&root, &environment, &native)
        }
        [host, config, command, selected] if command == "install" || command == "verify" => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            let shared = shared::Shared::read(&root, config, &native)?;
            shared_command(
                command,
                || shared.install(&root, &environment, &native, selected),
                || shared.verify(&root, &environment, &native, selected),
                || BuildFailure::from("unknown native bootstrap command or arguments"),
            )
        }
        [command, host, config] if command == "construct-owner-stage" => {
            bootstrap(host, config, true)
        }
        [host, config] => bootstrap(host, config, false),
        _ => Err("unknown native bootstrap command or arguments".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b2f4936dedc89538264752da1b29d0a95c63ff4b725a9abae1273b4bc0ab969 Print the failure message returned by cli_result to stderr and return its status.
fn finish(result: Result<(), BuildFailure>) -> u8 {
    let (status, message) = chrono_host_bootstrap::construction::cli_result(result);
    if let Some(message) = message {
        eprintln!("E_BOOTSTRAP: {message}");
    }
    status
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b36f5b735f9103e67d7e09bdd6f90469ad2bd232cbcd43ce0cb63425667b0c3a Supply the metadata observation, child pipes, JSON events and wait status to dispatch_logging, with_log, write_events and diagnostic_exit.
fn logged(root: &Path, operation: &str) -> Result<u8, String> {
    use std::{
        io::{BufRead, BufReader, Write},
        process::{Command, Stdio},
    };
    let config = root
        .join(".chrono-harness/logging.json")
        .symlink_metadata()
        .map(|_| ())
        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
    chrono_host_bootstrap::construction::dispatch_logging(
        config,
        || finish(run()),
        || {
            let mut child = Command::new("chrono-diagnostics")
                .arg("cli-events-v1")
                .arg(root)
                .args(["chrono-host-bootstrap", operation])
                .arg(std::process::id().to_string())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|e| format!("chrono-diagnostics cli-events-v1: {e}"))?;
            let mut writer = child.stdin.take().expect("piped stdin");
            let mut reader = BufReader::new(child.stdout.take().expect("piped stdout"));
            let result = (|| -> Result<u8, String> {
                let mut line = String::new();
                reader.read_line(&mut line).map_err(|e| e.to_string())?;
                let result = with_log(
                    serde_json::from_str::<serde_json::Value>(&line).ok()
                        == Some(json!({"ready":true})),
                    run,
                )?;
                let (status, message) = chrono_host_bootstrap::construction::cli_result(result);
                chrono_host_bootstrap::construction::write_events(
                    &mut writer,
                    status,
                    message,
                    |stream, error| {
                        serde_json::to_writer(
                            &mut *stream,
                            &json!({"diagnostic":format!("E_BOOTSTRAP: {error}")}),
                        )
                        .map_err(|e| e.to_string())?;
                        stream.write_all(b"\n").map_err(|e| e.to_string())?;
                        Ok(stream)
                    },
                    |message| eprintln!("E_BOOTSTRAP: {message}"),
                    |stream, code| {
                        serde_json::to_writer(&mut *stream, &json!({"exit_code":code}))
                            .map_err(|e| e.to_string())?;
                        stream
                            .write_all(b"\n")
                            .and_then(|()| stream.flush())
                            .map_err(|e| e.to_string())
                    },
                )
            })();
            drop(writer);
            let status = child.wait().map_err(|e| e.to_string())?;
            chrono_host_bootstrap::construction::diagnostic_exit(result, status.code(), |wanted| {
                format!("chrono-diagnostics cli-events-v1 exited {status} after {wanted}")
            })
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 711aa886c8f412473732e3096f0d1ee5a92930790b3e1f8439a5829f3cd2ae84 Decode OS arguments, route component checks via component_entry and handle other CLI commands and logging.
fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if let [command, entry, bash_major, recipe, rest @ ..] = arguments.as_slice() {
        use chrono_host_bootstrap::verified_bindings::component_check;
        if let Some(code) = component_check::component_entry(command.as_encoded_bytes(), |inner| {
            component_check::command::run(inner, entry, bash_major, Path::new(recipe), rest)
        }) {
            return code.into();
        }
    }
    match arguments.as_slice() {
        [command, entry, target, runner, rest @ ..] if command == "development-check" => {
            let base = match rest {
                [] => None,
                [base] => Some(base.as_os_str()),
                _ => {
                    eprintln!("usage: development-check ENTRY TARGET_REF RUNNER [BASE]");
                    return ExitCode::from(2);
                }
            };
            return match chrono_host_bootstrap::verified_bindings::development::run(
                entry, target, runner, base,
            ) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("development check: {error}");
                    ExitCode::from(1)
                }
            };
        }
        [command, rest @ ..] if command == "native-scratch" => {
            let result = (|| -> std::io::Result<u8> {
                let root = std::env::current_dir()?.canonicalize()?;
                let git = std::ffi::OsStr::new("git");
                match rest {
                    [action, program, args @ ..] if action == "run" => {
                        chrono_host_bootstrap::native_scratch::run(&root, program, args, git)
                    }
                    [action, seconds] if action == "maintain-legacy" => {
                        chrono_host_bootstrap::native_scratch::legacy_cli(&root, seconds, git)
                    }
                    [action, seconds] if action == "maintain" => {
                        let seconds = seconds
                            .to_str()
                            .and_then(|v| v.parse().ok())
                            .ok_or_else(|| std::io::Error::other("invalid retention seconds"))?;
                        let removed =
                            chrono_host_bootstrap::native_scratch::maintain(&root, seconds, git)?;
                        println!("native check directories removed: {removed}");
                        Ok(0)
                    }
                    _ => Err(std::io::Error::other(
                        "usage: native-scratch run PROGRAM [ARG ...] | maintain SECONDS | maintain-legacy SECONDS",
                    )),
                }
            })();
            return match result {
                Ok(code) => code.into(),
                Err(error) => {
                    eprintln!("native scratch: {error}");
                    2.into()
                }
            };
        }
        [command, script] if command == "ci-hosted-delegate-v1" => {
            return chrono_host_bootstrap::verified_bindings::hosted_setup::delegate(Path::new(
                script,
            ))
            .into();
        }
        [command, request]
            if command == "ci-hosted-setup-v1" || command == "check-installation-v1" =>
        {
            use chrono_host_bootstrap::verified_bindings::hosted_setup;
            let request = Path::new(request);
            return if command == "ci-hosted-setup-v1" {
                hosted_setup::bootstrap(request)
            } else {
                hosted_setup::check(request)
            }
            .into();
        }
        [command, request, flags @ ..] if command == "ci-install-batch-v1" => {
            return match chrono_host_bootstrap::verified_bindings::ci_batch::install(
                Path::new(request),
                flags,
            ) {
                Ok(code) => code.into(),
                Err(message) => {
                    eprintln!("{message}");
                    1.into()
                }
            };
        }
        [command, request, tools @ ..] if command == "ci-install-component-v1" => {
            return match chrono_host_bootstrap::template::ci_install_component(
                Path::new(request),
                tools,
            ) {
                Ok(code) => code.into(),
                Err(message) => {
                    eprintln!("{message}");
                    1.into()
                }
            };
        }
        [command, tools @ ..] if command == "ci-install-tools-v1" => {
            return match chrono_host_bootstrap::template::ci_install_tools(tools) {
                Ok(code) => code.into(),
                Err(message) => {
                    eprintln!("{message}");
                    1.into()
                }
            };
        }
        [command, manager, tools @ ..] if command == "ci-link-tools-v1" => {
            return match chrono_host_bootstrap::template::ci_link_tools(manager, tools, false) {
                Ok(code) => code.into(),
                Err(message) => {
                    eprintln!("{message}");
                    1.into()
                }
            };
        }
        [command, selection] if command == "ci-install-table-v1" => {
            let check_storage_and_links = match selection.to_str() {
                Some("manager") => false,
                Some("manager-storage-links") => true,
                _ => {
                    eprintln!("expected manager or manager-storage-links");
                    return ExitCode::from(2);
                }
            };
            print!(
                "{}",
                chrono_host_bootstrap::template::ci_install_table(check_storage_and_links)
            );
            return ExitCode::SUCCESS;
        }
        _ => {}
    }
    if arguments
        .first()
        .is_some_and(|arg| arg == "prepare-template")
    {
        let repository = match arguments.as_slice() {
            [_] => None,
            [_, flag, name] if flag == "--template-repository" && name.to_str().is_some() => {
                name.to_str()
            }
            _ => {
                eprintln!("usage: prepare-template [--template-repository OWNER/REPO]");
                return ExitCode::from(2);
            }
        };
        return match chrono_host_bootstrap::template::run(repository) {
            Ok(message) => {
                println!("{message}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("E_BOOTSTRAP_TEMPLATE: {error}");
                2.into()
            }
        };
    }
    if arguments.first().and_then(|arg| arg.to_str()) == Some("original-report-v1") {
        use std::io::Write;
        let read = || -> Result<(), String> {
            if arguments.len() != 1 {
                return Err("original-report-v1 reads its query from stdin".into());
            }
            let root = std::env::current_dir().map_err(|e| e.to_string())?;
            let reply = chrono_host_bootstrap::report_query::read(
                &root,
                &std::env::vars_os().collect(),
                std::io::stdin().lock(),
            )?;
            let mut out = std::io::stdout().lock();
            serde_json::to_writer(&mut out, &reply).map_err(|e| e.to_string())?;
            out.flush().map_err(|e| e.to_string())
        };
        return match read() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("E_BOOTSTRAP_ORIGINAL: {e}");
                2.into()
            }
        };
    }
    let text = |i: usize| arguments.get(i).and_then(|arg| arg.to_str()).unwrap_or("");
    let host = log_host(arguments.len(), text(0), text(2));
    let default_root = arguments
        .windows(2)
        .find(|pair| pair[0] == "--host-root")
        .map(|pair| Path::new(&pair[1]))
        .unwrap_or(Path::new("."));
    let (root, operation) = match host {
        Some((index, operation)) => (Path::new(&arguments[index]), operation),
        None => (
            default_root,
            arguments.first().and_then(|arg| arg.to_str()).unwrap_or(""),
        ),
    };
    match logged(root, operation) {
        Ok(code) => code.into(),
        Err(error) => {
            eprintln!("{error}");
            2.into()
        }
    }
}
