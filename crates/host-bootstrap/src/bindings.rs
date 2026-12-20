//! 工具绑定的 JSON 和原生 IO 适配；身份与选择判断复用同源证明内核。
#[cfg(not(verus_keep_ghost))]
use crate::codec::{json, typed};
#[cfg(not(verus_keep_ghost))]
use crate::files::file_identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{self as policy, DeclarationSource, Executable};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    process::Output,
};

#[cfg(not(verus_keep_ghost))]
pub type Environment = BTreeMap<OsString, OsString>;
#[cfg(not(verus_keep_ghost))]
pub use policy::NativePlatform;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 42018b5df974838a46fa05a79ac5288d5513ee210cae620c3e1fedd93cd4a1e7 Convert OS and architecture constants with native_platform_names and own the platform strings.
pub fn native_platform() -> Result<NativePlatform, String> {
    let (system, machine) = native_platform_names(std::env::consts::OS, std::env::consts::ARCH)
        .map_err(|system| format!("unsupported bootstrap platform: {system}"))?;
    Ok(NativePlatform {
        system: system.into(),
        machine: machine.into(),
    })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Binding {
    Rustup,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    #[serde(rename = "schema")]
    _schema: String,
    platforms: BTreeMap<String, Platform>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Platform {
    tools: Tools<Binding>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Tools<T> {
    pub cargo: T,
    pub rustc: T,
}

#[cfg(not(verus_keep_ghost))]
pub struct Declarations {
    pub tools: Tools<Binding>,
}

#[cfg(not(verus_keep_ghost))]
impl Declarations {
    /// 注册表字节由当前源码读取方提供，历史端点仍只读取固定数据。
    // verus-boundary 6086370be17258e48651535257f0c2514e74a8ca52b5dacb8ebdd6b6aa30f5c2 Decode JSON platform and source fields and supply typed direct and registry decoders to declarations and registry_tools.
    pub fn parse(
        config_bytes: &[u8],
        native: &NativePlatform,
        registry_bytes: Option<&[u8]>,
    ) -> Result<Option<Self>, String> {
        let config = json(config_bytes)?;
        let required = config
            .get("require_tool_bindings")
            .map(typed::<bool>)
            .transpose()?
            .unwrap_or(false);
        let platform = config
            .get("native_platform")
            .map(typed::<NativePlatform>)
            .transpose()?;
        let platform_matches = policy::platform_matches(platform.as_ref(), native);
        let source = policy::declaration_source(
            config.get("tool_bindings_registry").is_some(),
            config.get("tool_bindings").is_some(),
            config.get("native_platform").is_some(),
            required,
            platform_matches,
        );
        let tools = declarations(
            source,
            || {
                typed::<Tools<Binding>>(&config["tool_bindings"]).map_err(|e| {
                    format!("tool_bindings: use cargo and rustc with source rustup: {e}")
                })
            },
            || {
                let path: String = typed(&config["tool_bindings_registry"])?;
                let bytes =
                    registry_bytes.ok_or("bootstrap toolchain registry bytes are missing")?;
                let registered = json(bytes).map_err(|e| format!("{path}: {e}"))?;
                registry_tools(
                    registered["schema"].as_str().unwrap_or(""),
                    || {
                        let mut registry: Registry =
                            typed(&registered).map_err(|e| format!("{path}: {e}"))?;
                        let key = format!("{}/{}", native.system, native.machine);
                        Ok(registry
                            .platforms
                            .remove(&key)
                            .ok_or_else(|| format!("{path}: missing platforms.{key}"))?
                            .tools)
                    },
                    || format!("{path}: use chrono-bootstrap-toolchains/v2 with platform tools"),
                )
            },
        )?;
        Ok(tools.map(|tools| Self { tools }))
    }

    /// Rustup selects both tools. Bind only the observations of this invocation.
    // verus-boundary cd18d2e6aa57d3c264eece6d96658a15e7541123a30f2a0189ba82e42c0952a1 Supply Rustup path observations and canonicalized compiler and wrapper environment values to absolute_tool and admit_compiler.
    pub fn select(
        &self,
        root: &Path,
        rustup: &Path,
        toolchain: &str,
        environment: &Environment,
    ) -> Result<Tools<Executable>, String> {
        let observe = |name: &str, source: &Binding| -> Result<Executable, String> {
            let Binding::Rustup = source;
            let output = capture(
                root,
                rustup,
                &["which", "--toolchain", toolchain, name],
                environment,
            )?;
            let path = PathBuf::from(output_text(output, "rustup which")?);
            absolute_tool(path.is_absolute(), name, || {
                executable(root, &path, name, environment)
            })
        };
        let cargo = observe("cargo", &self.tools.cargo)?;
        let rustc = observe("rustc", &self.tools.rustc)?;
        let compiler = environment
            .get(OsStr::new("RUSTC"))
            .filter(|value| !value.is_empty())
            .map(|value| fs::canonicalize(root.join(value)).map_err(|error| error.to_string()))
            .transpose()?;
        let inherited = compiler
            .as_ref()
            .map(|value| value.to_str().ok_or("non UTF-8 inherited compiler"))
            .transpose()?;
        let selected_compiler = fs::canonicalize(&rustc.path).map_err(|error| error.to_string())?;
        let wrapper = |key| {
            environment
                .get(OsStr::new(key))
                .map(|value| value.to_str().ok_or("non UTF-8 compiler wrapper"))
                .transpose()
        };
        let (cargo, rustc) = admit_compiler(
            cargo,
            rustc,
            selected_compiler
                .to_str()
                .ok_or("non UTF-8 compiler path")?,
            inherited,
            wrapper("RUSTC_WRAPPER")?,
            wrapper("RUSTC_WORKSPACE_WRAPPER")?,
        )?;
        Ok(Tools { cargo, rustc })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 51978b01a372302566f49542a8159319de519d0c8b313635a80f574891a9d572 Read symlink_metadata and format the diagnostic for physical.
fn physical_file(path: &Path) -> Result<(), String> {
    let metadata = fs::symlink_metadata(path).map_err(|error| error.to_string())?;
    crate::files::physical((), metadata.file_type().is_file()).ok_or_else(|| {
        format!(
            "bound executable is not a physical regular file: {}",
            path.display()
        )
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b3fbaf629787bc5b7546ac517312866414a621a69dc26ce03ef19868cf9b2b89 Observe regular files and hashes before and after the version command, supplying output_text and path conversion to probe_result.
fn executable(
    root: &Path,
    path: &Path,
    name: &str,
    environment: &Environment,
) -> Result<Executable, String> {
    physical_file(path)?;
    let (before, _) = file_identity(path)?;
    let output = capture(root, path, &["--version"], environment)?;
    physical_file(path)?;
    let (after, _) = file_identity(path)?;
    probe_result(
        before,
        &after,
        output_text(output, name),
        name,
        path.to_str(),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::descriptors::command;

#[cfg(not(verus_keep_ghost))]
// verus-boundary bab3082e9b1cca1b1060b304072a396dcdbc94e9f8a364cfd4f6e80ef71cf639 Capture the command's OS exit status and byte streams.
pub(crate) fn capture(
    root: &Path,
    program: &Path,
    args: &[&str],
    environment: &Environment,
) -> Result<Output, String> {
    command(root, program, args, environment)?
        .output()
        .map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 71929f9b90baa26741d0d2fc86e20bbd8a49edb4dedc0f7cca42f08ec05c0b5e Convert the selected output_bytes channel from OS bytes to a UTF-8 value or a status diagnostic.
pub(crate) fn output_text(output: Output, name: &str) -> Result<String, String> {
    let stdout =
        crate::execution::output_bytes(output.status.success(), output.stdout, output.stderr)
            .map_err(|stderr| {
                format!(
                    "{name} failed: {}; stderr: {}",
                    output.status,
                    String::from_utf8_lossy(&stderr)
                )
            })?;
    String::from_utf8(stdout)
        .map(|text| text.trim().to_owned())
        .map_err(|error| error.to_string())
}

#[cfg(verus_keep_ghost)]
use super::{self as policy, DeclarationSource, Executable, artifact_identity::equal_text};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity::equal_text;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn declarations<T,D,R>(source:DeclarationSource, direct:D,registry:R)
    -> (out:Result<Option<T>,String>)
    where D:FnOnce()->Result<T,String>,R:FnOnce()->Result<T,String>,
    requires direct.requires(()), registry.requires(()),
    ensures match source {
        DeclarationSource::Reject => out.is_err() &&
            out->Err_0@ == "conflicting or missing native bootstrap binding declarations"@,
        DeclarationSource::Unbound => out == Ok(None),
        DeclarationSource::Direct => match out {
            Ok(Some(t)) => direct.ensures((),Ok::<T,String>(t)),
            Err(e) => direct.ensures((),Err::<T,String>(e)),
            _ => false,
        },
        DeclarationSource::Registry => match out {
            Ok(Some(t)) => registry.ensures((),Ok::<T,String>(t)),
            Err(e) => registry.ensures((),Err::<T,String>(e)),
            _ => false,
        },
    },
{
    match source {
        DeclarationSource::Reject => Err("conflicting or missing native bootstrap binding declarations".to_string()),
        DeclarationSource::Unbound => Ok(None),
        DeclarationSource::Direct => Ok(Some(direct()?)),
        DeclarationSource::Registry => Ok(Some(registry()?)),
    }
}

pub fn registry_tools<T,F,G>(schema:&str, decode:F, invalid:G) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>, G:FnOnce()->String,
    requires decode.requires(()), invalid.requires(()),
    ensures if schema@ == "chrono-bootstrap-toolchains/v2"@ { decode.ensures((),out) }
        else { out.is_err() && invalid.ensures((),out->Err_0) },
{
    if !policy::registry_matches(schema) { return Err(invalid()); }
    decode()
}

pub fn absolute_tool<T,F:FnOnce()->Result<T,String>>(absolute:bool,name:&str,probe:F)
    -> (out:Result<T,String>)
    requires probe.requires(()),
    ensures if absolute { probe.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "rustup selected non-absolute "@ + name@ + " path"@ },
{
    if !absolute {
        let mut msg="rustup selected non-absolute ".to_string();
        msg.push_str(name);
        msg.push_str(" path");
        return Err(msg);
    }
    probe()
}

pub fn admit_compiler<T>(cargo:T, rustc:T, selected:&str, inherited:Option<&str>, wrapper:Option<&str>,
    workspace:Option<&str>) -> (out:Result<(T,T),String>)
    ensures if (inherited.is_none() || inherited.unwrap()@ == ""@ || inherited.unwrap()@ == selected@)
        && (wrapper.is_none() || wrapper.unwrap()@ == ""@)
        && (workspace.is_none() || workspace.unwrap()@ == ""@) { out == Ok((cargo,rustc)) }
        else { out.is_err() && out->Err_0@ == "inherited compiler selection or wrapper differs from binding"@ },
{
    if !policy::compiler_selection(selected,inherited,wrapper,workspace) {
        return Err("inherited compiler selection or wrapper differs from binding".to_string());
    }
    Ok((cargo,rustc))
}

pub fn probe_result(before:String,after:&str,version:Result<String,String>,name:&str,path:Option<&str>)
    -> (out:Result<Executable,String>)
    ensures if version.is_err() { out == Err(version->Err_0) }
        else if before@ != after@ { out.is_err() && out->Err_0@ == name@ + " changed during version probe"@ }
        else if path.is_none() { out.is_err() && out->Err_0@ == "non UTF-8 executable path"@ }
        else { out.is_ok() && out->Ok_0.path@ == path.unwrap()@ && out->Ok_0.version == version->Ok_0
            && out->Ok_0.sha256 == before },
{
    let version=version?;
    if !probe_unchanged(before.as_str(),after) {
        let mut message=name.to_string();
        message.push_str(" changed during version probe");
        return Err(message);
    }
    let path=match path { Some(value)=>value.to_string(),None=>return Err("non UTF-8 executable path".to_string()) };
    Ok(Executable{path,sha256:before,version})
}


/// Compare only observations from opposite ends of the same command.
pub fn probe_unchanged(before:&str,after:&str) -> (valid:bool)
    ensures valid == (before@ == after@),
{
    equal_text(before,after)
}

pub fn native_platform_names<'a>(os: &'a str, arch: &'a str)
    -> (platform: Result<(&'static str, &'a str), &'a str>)
    ensures platform == if os@ == "macos"@ {
        Ok(("Darwin", if arch@ == "aarch64"@ { "arm64" } else { arch }))
    } else if os@ == "linux"@ {
        Ok(("Linux", arch))
    } else {
        Err(os)
    },
{
    if equal_text(os, "macos") {
        Ok(("Darwin", if equal_text(arch, "aarch64") { "arm64" } else { arch }))
    } else if equal_text(os, "linux") {
        Ok(("Linux", arch))
    } else {
        Err(os)
    }
}
}
