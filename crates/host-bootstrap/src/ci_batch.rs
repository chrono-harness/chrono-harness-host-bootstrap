//! Batch mise installation and storage admission for hosts that publish links after all installations.
use vstd::prelude::*;

verus! {
pub fn expand_link<T>(first:bool,target:T,suffix:T) -> (out:Option<(T,T)>)
    ensures out==if first {Some((target,suffix))} else {None},
{
    if first {Some((target,suffix))} else {None}
}

pub fn refresh_asset(output:&mut Vec<u8>,through_url:&[u8],prefix:&[u8],asset:Option<&[u8]>,id:&[u8]) -> (done:bool)
    ensures done==(asset.is_some() && forall|i:int| 0<=i<asset.unwrap().len() ==>
        asset.unwrap()@[i]!=63 && asset.unwrap()@[i]!=35),
        final(output)@==if done {old(output)@+through_url@+b"?request="@+id@}
            else {old(output)@+prefix@},
{
    if let Some(path)=asset {
        if plain_asset(path) {
            output.extend_from_slice(through_url);
            output.extend_from_slice(b"?request=");
            output.extend_from_slice(id);
            return true;
        }
    }
    output.extend_from_slice(prefix);
    false
}

pub fn tool_target<T,E,F:FnOnce()->Result<T,E>>(fixed:Option<T>,lookup:F) -> (out:Result<T,E>)
    requires lookup.requires(()),
    ensures match fixed {
        Some(path)=>out==Ok(path),
        None=>lookup.ensures((),out),
    },
{
    match fixed {Some(path)=>Ok(path),None=>lookup()}
}

pub fn install_batch<T,E,R,I>(rust:bool,sdk:R,install:I)->(out:Result<Option<T>,E>)
    where R:FnOnce()->Result<T,E>,I:FnOnce()->Result<(),E>,
    requires sdk.requires(()),install.requires(()),
    ensures match out {
        Ok(Some(tools))=>rust && sdk.ensures((),Ok::<T,E>(tools)) && install.ensures((),Ok::<(),E>(())),
        Ok(None)=> !rust && install.ensures((),Ok::<(),E>(())),
        Err(e)=>(rust && sdk.ensures((),Err::<T,E>(e))) || (install.ensures((),Err::<(),E>(e))
            && (!rust || exists|t:T| #[trigger] sdk.ensures((),Ok::<T,E>(t)))),
    },
{
    let tools=if rust {
        let t=sdk()?;
        assert(sdk.ensures((),Ok::<T,E>(t)));
        Some(t)
    } else {None};
    install()?;
    Ok(tools)
}


#[verifier::prophetic]
pub open spec fn outside<T,E,F:Fn(usize)->Result<(T,bool),E>>(observe:F,i:usize) -> bool {
    exists|path:T| #[trigger] observe.ensures((i,),Ok::<(T,bool),E>((path,false)))
}

/// Check data, installs, store and downloads in that order, stopping at the first conflict or error.
pub fn storage_conflict<T,E,F:Fn(usize)->Result<(T,bool),E>>(observe:F) -> (out:Result<Option<T>,E>)
    requires forall|i:usize| i<4 ==> observe.requires((i,)),
    ensures match out {
        Ok(None)=>forall|j:usize| j<4 ==> outside(observe,j),
        Ok(Some(path))=>exists|i:usize| i<4 && #[trigger] observe.ensures((i,),Ok::<(T,bool),E>((path,true)))
            && forall|j:usize| j<i ==> outside(observe,j),
        Err(e)=>exists|i:usize| i<4 && #[trigger] observe.ensures((i,),Err::<(T,bool),E>(e))
            && forall|j:usize| j<i ==> outside(observe,j),
    },
{
    let mut i = 0;
    while i < 4
        invariant i<=4, forall|j:usize| j<4 ==> observe.requires((j,)),
            forall|j:usize| j<i ==> outside(observe,j),
        decreases 4-i,
    {
        let (path,inside)=observe(i)?;
        if super::equal_text(super::ci_storage(inside),"reject") { return Ok(Some(path)); }
        assert(observe.ensures((i,),Ok::<(T,bool),E>((path,false))));
        assert(outside(observe,i));
        i+=1;
    }
    Ok(None)
}

pub enum RequestState<C,P> { Invalid, Storage(P,Ghost<C>), Flags(Ghost<C>), Ready(C,bool) }

pub fn admit_request<C,P,E,F:FnOnce()->Result<(C,Option<P>),E>>(
    declared:bool,prepare:F,count:usize,first:&[u8]
) -> (out:Result<RequestState<C,P>,E>)
    requires prepare.requires(()),
    ensures match out {
        Ok(RequestState::Invalid)=>!declared,
        Err(e)=>declared && prepare.ensures((),Err::<(C,Option<P>),E>(e)),
        Ok(RequestState::Storage(p,c))=>declared && prepare.ensures((),Ok::<(C,Option<P>),E>((c@,Some(p)))),
        Ok(RequestState::Flags(c))=>declared && prepare.ensures((),Ok::<(C,Option<P>),E>((c@,None)))
            && count>0 && (count!=1 || (first@!=b"--with-rust"@ && first@!=b"--with-rust=true"@ && first@!=b"--with-rust=false"@)),
        Ok(RequestState::Ready(c,rust))=>declared && prepare.ensures((),Ok::<(C,Option<P>),E>((c,None))) && (
            (count==0 && !rust) || (count==1 && (if rust {
                first@==b"--with-rust"@ || first@==b"--with-rust=true"@
            } else { first@==b"--with-rust=false"@ }))),
    },
{
    if !declared { return Ok(RequestState::Invalid); }
    let (context,inside)=prepare()?;
    assert(prepare.ensures((),Ok::<(C,Option<P>),E>((context,inside))));
    if let Some(path)=inside {
        assert(prepare.ensures((),Ok::<(C,Option<P>),E>((context,Some(path)))));
        return Ok(RequestState::Storage(path,Ghost(context)));
    }
    assert(prepare.ensures((),Ok::<(C,Option<P>),E>((context,None))));
    match rust_flag(count,first) {
        None=>Ok(RequestState::Flags(Ghost(context))),
        Some(rust)=>Ok(RequestState::Ready(context,rust)),
    }
}

pub enum Component<T> { Fixed(T), Download, Missing }
pub fn component<T>(hosted: bool, fixed: Option<T>) -> (selected: Component<T>)
    ensures selected == match fixed {
        Some(value) => Component::Fixed(value),
        None => if hosted { Component::Missing } else { Component::Download },
    },
{
    match fixed {
        Some(value) => Component::Fixed(value),
        None => if hosted { Component::Missing } else { Component::Download },
    }
}

pub enum Storage<T> { Direct(T), Xdg(T), Home }

pub fn storage<T>(custom: Option<T>, mise: Option<T>, xdg: Option<T>) -> (path: Storage<T>)
    ensures path == match (custom, mise, xdg) {
        (Some(value), _, _) => Storage::Direct(value),
        (_, Some(value), _) => Storage::Direct(value),
        (_, _, Some(value)) => Storage::Xdg(value),
        _ => Storage::Home,
    },
{
    match store_source(custom.is_some(), mise.is_some(), xdg.is_some()) {
        Store::Override => Storage::Direct(custom.expect("override selected")),
        Store::Mise => Storage::Direct(mise.expect("mise selected")),
        Store::Xdg => Storage::Xdg(xdg.expect("xdg selected")),
        Store::Home => Storage::Home,
    }
}

pub enum Failure { Child(u8), Error(String) }

pub fn batch_result(result: Result<(), Failure>) -> (status: Result<u8, String>)
    ensures status == match result {
        Ok(()) => Ok(0u8), Err(Failure::Child(code)) => Ok(code),
        Err(Failure::Error(message)) => Err(message),
    },
{
    match result {
        Ok(()) => Ok(0), Err(Failure::Child(code)) => Ok(code),
        Err(Failure::Error(message)) => Err(message),
    }
}

pub fn child_output<T>(success: bool, exit: u8, stdout: T) -> (out: Result<T,Failure>)
    ensures out == if success { Ok(stdout) } else { Err(Failure::Child(exit)) },
{
    if success { Ok(stdout) } else { Err(Failure::Child(exit)) }
}

pub enum Admission { Invalid, Denied, Allowed }

pub fn executable<F: FnOnce() -> bool>(valid_path: bool, check: F) -> (result: Admission)
    requires valid_path ==> check.requires(()),
    ensures match result {
        Admission::Invalid => !valid_path,
        Admission::Denied => valid_path && check.ensures((), false),
        Admission::Allowed => valid_path && check.ensures((), true),
    },
{
    if !valid_path { Admission::Invalid }
    else if !check() { Admission::Denied } else { Admission::Allowed }
}

pub open spec fn name_byte(b: u8, variable: bool, first: bool) -> bool {
    (65 <= b <= 90) || (97 <= b <= 122) || (48 <= b <= 57 && (!variable || !first))
        || (variable && b == 95) || (!variable && !first && b == 45)
}

pub open spec fn valid_token(value: Seq<u8>, variable: bool) -> bool {
    value.len() > 0 && forall|i:int| 0 <= i < value.len() ==> name_byte(#[trigger] value[i], variable, i == 0)
}

pub fn token(bytes: &[u8], variable: bool) -> (ok: bool)
    ensures ok == valid_token(bytes@,variable),
{
    if bytes.is_empty() { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j:int| 0 <= j < i ==> name_byte(#[trigger] bytes@[j],variable,j == 0),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(65 <= b && b <= 90 || 97 <= b && b <= 122
            || 48 <= b && b <= 57 && (!variable || i != 0)
            || variable && b == 95 || !variable && i != 0 && b == 45) {
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn known_component(tools: Seq<String>, pair: (String,String)) -> bool {
    super::name_member(tools, pair.0@) && valid_token(vstd::utf8::encode_utf8(pair.1@), true)
}

pub fn declared(storage: &[u8], stage: &[u8], tools: &Vec<String>, components: &[(String,String)]) -> (ok: bool)
    ensures ok == (valid_token(storage@,true) && stage.len() > 0
        && (forall|i:int| 0 <= i < stage.len() ==> stage@[i] != 47)
        && (forall|i:int| 0 <= i < tools.len() ==> valid_token(vstd::utf8::encode_utf8((#[trigger] tools@[i])@),false))
        && (forall|i:int| 0 <= i < components.len() ==> known_component(tools@, #[trigger] components@[i]))),
{
    if !token(storage,true) || stage.is_empty() { return false; }
    let mut k = 0;
    while k < stage.len()
        invariant k <= stage.len(), forall|j:int| 0 <= j < k ==> stage@[j] != 47,
        decreases stage.len() - k,
    {
        if stage[k] == 47 { return false; }
        k += 1;
    }
    let mut i = 0;
    while i < tools.len()
        invariant i <= tools.len(), forall|j:int| 0 <= j < i ==> valid_token(vstd::utf8::encode_utf8((#[trigger] tools@[j])@),false),
        decreases tools.len() - i,
    {
        if !token(tools[i].as_str().as_bytes(),false) { return false; }
        i += 1;
    }
    let mut n = 0;
    while n < components.len()
        invariant n <= components.len(), forall|j:int| 0 <= j < n ==> known_component(tools@, #[trigger] components@[j]),
        decreases components.len() - n,
    {
        let pair = &components[n];
        if !super::contains_name(tools, pair.0.as_str()) || !token(pair.1.as_str().as_bytes(), true) {
            assert(!known_component(tools@, *pair));
            return false;
        }
        n += 1;
    }
    true
}

pub fn rust_flag(count: usize, first: &[u8]) -> (choice: Option<bool>)
    ensures choice == if count == 0 { Some(false) }
        else if count != 1 { None }
        else if first@ == b"--with-rust"@ || first@ == b"--with-rust=true"@ { Some(true) }
        else if first@ == b"--with-rust=false"@ { Some(false) } else { None },
{
    if count == 0 { return Some(false); }
    if count != 1 { return None; }
    if super::artifact_identity::equal_bytes(first,b"--with-rust")
        || super::artifact_identity::equal_bytes(first,b"--with-rust=true") { Some(true) }
    else if super::artifact_identity::equal_bytes(first,b"--with-rust=false") { Some(false) }
    else { None }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Store { Override, Mise, Xdg, Home }
pub fn store_source(custom: bool, mise: bool, xdg: bool) -> (source: Store)
    ensures source == if custom { Store::Override } else if mise { Store::Mise }
        else if xdg { Store::Xdg } else { Store::Home },
{
    if custom { Store::Override } else if mise { Store::Mise }
    else if xdg { Store::Xdg } else { Store::Home }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Link { Keep, Replace, Create, Reject }
pub fn binding(link: bool, same: bool, occupied: bool) -> (action: Link)
    ensures action == if link { if same { Link::Keep } else { Link::Replace } }
        else if occupied { Link::Reject } else { Link::Create },
{
    if link { if same { Link::Keep } else { Link::Replace } }
    else if occupied { Link::Reject } else { Link::Create }
}

/// A refresh is valid only when no existing query or fragment follows the release path.
pub fn plain_asset(path: &[u8]) -> (plain: bool)
    ensures plain == (forall|i: int| 0 <= i < path.len() ==> path@[i] != 63 && path@[i] != 35),
{
    let mut i = 0;
    while i < path.len()
        invariant i <= path.len(), forall|j: int| 0 <= j < i ==> path@[j] != 63 && path@[j] != 35,
        decreases path.len() - i,
    {
        if path[i] == 63 || path[i] == 35 { return false; }
        i += 1;
    }
    true
}

pub fn install_rust(hosted: bool, requested: bool) -> (enabled: bool)
    ensures enabled == (!hosted || requested),
{ !hosted || requested }
}

#[cfg(not(verus_keep_ghost))]
pub use native::install;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Component as ComponentSource, Failure, Link, Storage, binding, install_rust};
    use crate::{
        template::{command_path_end, component_path, with_ci_manager},
        verified_bindings::native_policy::shell_exit,
    };
    use serde::Deserialize;
    use std::{
        collections::{HashSet, VecDeque},
        env,
        ffi::{OsStr, OsString},
        fs, io,
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            fs::symlink,
            process::ExitStatusExt,
        },
        path::{Component, Path, PathBuf},
        process::{Command, Stdio},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        storage_override: String,
        stage_prefix: String,
        recipe: PathBuf,
        tools: Vec<String>,
        components: Vec<(String, String)>,
    }

    // verus-boundary f657b33d9eaec0d965f87f5671edcfc4f115e9db193cb51e7428bc7a18340edd Read a nonempty OS variable without assuming UTF-8.
    fn nonempty(name: &str) -> Option<OsString> {
        env::var_os(name).filter(|v| !v.is_empty())
    }

    // verus-boundary f6bc73eec914e2e8665066b9310fb85c0144774ccbd73417e8a6efbb78c21b67 Append a literal suffix to a native OsString and construct a path.
    fn with_suffix(mut base: OsString, suffix: &str) -> PathBuf {
        base.push(suffix);
        PathBuf::from(base)
    }

    // verus-boundary bc17da5f956f91f27713bd7aa5898f6373fd20659304609d2e3667056abd704c Read the OS overrides and apply the verified storage precedence to native directory names.
    fn data_directory(name: &str) -> Result<PathBuf, String> {
        let custom = nonempty(name);
        let mise = nonempty("MISE_DATA_DIR");
        let xdg = nonempty("XDG_DATA_HOME");
        Ok(match super::storage(custom, mise, xdg) {
            Storage::Direct(path) => PathBuf::from(path),
            Storage::Xdg(path) => with_suffix(path, "/mise"),
            Storage::Home => with_suffix(
                env::var_os("HOME").ok_or("HOME: parameter not set")?,
                "/.local/share/mise",
            ),
        })
    }

    // Expand each existing symbolic link before traversing subsequent components,
    // including .. following a link. Absent suffixes still select a storage path.
    // verus-boundary 677f88f6fb87dc5fd855015796d4b1cbd85d06ab54c03d4431c4cec13387f5b8 Read native path components and symlink targets, passing the active expansion set and deferred suffix to expand_link.
    fn resolved(path: &Path, checkout: &Path) -> io::Result<PathBuf> {
        let mut current = checkout.to_owned();
        let mut remaining = VecDeque::from([(path.to_owned(), None)]);
        let mut expanding = HashSet::new();
        while let Some((path, finished_link)) = remaining.pop_front() {
            if let Some(link) = finished_link {
                expanding.remove(&link);
            }
            let mut parts = path.components();
            while let Some(part) = parts.next() {
                match part {
                    Component::RootDir => current = PathBuf::from("/"),
                    Component::CurDir => (),
                    Component::ParentDir => {
                        current.pop();
                    }
                    Component::Normal(name) => {
                        let next = current.join(name);
                        if let Ok(target) = fs::read_link(&next) {
                            let Some((target, suffix)) = super::expand_link(
                                expanding.insert(next.clone()),
                                target,
                                parts.as_path().to_owned(),
                            ) else {
                                return Err(io::Error::other(format!(
                                    "too many symbolic links: {}",
                                    next.display()
                                )));
                            };
                            remaining.push_front((suffix, Some(next)));
                            remaining.push_front((target, None));
                            break;
                        }
                        current = next;
                    }
                    Component::Prefix(_) => unreachable!(),
                }
            }
        }
        Ok(current)
    }

    // verus-boundary 345af3b7c750a33fb50e2d9e63c0a1a3f3392efb832bc6118c161dc4210cc4e2 Read OS storage overrides and resolve native paths for storage_conflict in data, installs, store and downloads order.
    fn checkout_storage(data: &Path, checkout: &Path) -> Result<Option<PathBuf>, String> {
        let installs = nonempty("MISE_INSTALLS_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| data.join("installs"));
        let store = nonempty("MISE_INSTALL_STORE_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| installs.clone());
        let downloads = nonempty("MISE_DOWNLOADS_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| data.join("downloads"));
        let paths = [data, &installs, &store, &downloads];
        super::storage_conflict(|i| {
            let target = resolved(paths[i], checkout).map_err(|e| e.to_string())?;
            let inside = target.starts_with(checkout);
            Ok((target, inside))
        })
    }

    // The caller's public hosted recipe refreshes organization release redirects only.
    // verus-boundary aa81f54e77823b5a50324666e151117bb4ae3b274ad4d2fddde54606d14212b2 Find native line, URL, quote and release path slices and supply each matched candidate to refresh_asset.
    fn fresh_recipe(source: &[u8], id: &[u8]) -> Vec<u8> {
        const PREFIX: &[u8] = b"url = \"https://github.com/chrono-harness/";
        const DOWNLOAD: &[u8] = b"/releases/download/";
        let mut out = Vec::with_capacity(source.len());
        for original in source.split_inclusive(|b| *b == b'\n') {
            let mut line = original;
            while let Some(start) = line.windows(PREFIX.len()).position(|bytes| bytes == PREFIX) {
                let after = start + PREFIX.len();
                let Some(length) = line[after..].iter().position(|b| *b == b'"') else {
                    break;
                };
                let end = after + length;
                let url = &line[after..end];
                let matched = url
                    .windows(DOWNLOAD.len())
                    .rposition(|bytes| bytes == DOWNLOAD)
                    .map(|offset| &url[offset + DOWNLOAD.len()..]);
                if super::refresh_asset(&mut out, &line[..end], &line[..after], matched, id) {
                    line = &line[end..];
                    break;
                }
                line = &line[after..];
            }
            out.extend_from_slice(line);
        }
        out
    }

    type ResultStep<T> = Result<T, Failure>;
    impl From<io::Error> for Failure {
        // verus-boundary 45639617fd1248b353eb2a6bbd9a5194e7f27422e32e520c2da79891059aebd3 Render an operating-system I/O error as the batch error diagnostic.
        fn from(e: io::Error) -> Self {
            Self::Error(e.to_string())
        }
    }
    // verus-boundary a2fa0386cda862db15e6798ffb737517fc3779d6270d2d0c5bb657052b2502cd Launch and capture a native process, feeding child_output the shell_exit code and bytes.
    fn child(command: &mut Command, capture: bool) -> ResultStep<OsString> {
        command
            .stdin(Stdio::inherit())
            .stderr(Stdio::inherit())
            .stdout(if capture {
                Stdio::piped()
            } else {
                Stdio::inherit()
            });
        let result = command.output()?;
        let mut path = super::child_output(
            result.status.success(),
            shell_exit(result.status.code(), result.status.signal()),
            result.stdout,
        )?;
        path.truncate(command_path_end(&path));
        Ok(OsString::from_vec(path))
    }

    // verus-boundary 4088c12aa589cd43dc0a324889f178b9f2bb8341f46f5a3a33fa3f829b428c2b Resolve OS variables and run native mise and link operations through component, executable, install_batch, tool_target and binding.
    fn batch(
        request: &Request,
        checkout: &Path,
        data: &Path,
        manager: &OsStr,
        stage: Option<&Path>,
        hosted: bool,
        rust: bool,
    ) -> ResultStep<()> {
        let mut tools = Vec::new();
        let mut fallback = Vec::new();
        let mut selected = std::collections::BTreeMap::new();
        for (name, variable) in &request.components {
            match super::component(hosted, nonempty(variable)) {
                ComponentSource::Missing => {
                    return Err(Failure::Error(format!(
                        "{variable}: missing fixed {name} from the installation Action"
                    )));
                }
                ComponentSource::Download => (),
                ComponentSource::Fixed(path) => {
                    selected.insert(name, path);
                }
            }
        }
        for name in &request.tools {
            tools.push((name.as_str(), selected.remove(name)));
        }
        for (name, fixed) in &tools {
            if let Some(path) = fixed {
                let mut prefix = nonempty("RUNNER_TEMP")
                    .ok_or_else(|| Failure::Error("RUNNER_TEMP: missing runner temp".into()))?;
                prefix.push("/chrono-component.");
                let valid = component_path(
                    path.as_bytes(),
                    prefix.as_bytes(),
                    format!("/{name}").as_bytes(),
                );
                match super::executable(valid, || {
                    rustix::fs::access(Path::new(path), rustix::fs::Access::EXEC_OK).is_ok()
                }) {
                    super::Admission::Invalid => {
                        return Err(Failure::Error(format!("Invalid verified {name} path")));
                    }
                    super::Admission::Denied => return Err(Failure::Child(1)),
                    super::Admission::Allowed => (),
                }
            } else {
                fallback.push(format!("http:{name}"));
            }
        }
        let staged;
        let directory = if hosted {
            let path = match stage {
                Some(dir) => dir,
                None => {
                    let parent = env::var_os("RUNNER_TEMP")
                        .ok_or_else(|| Failure::Error("RUNNER_TEMP: parameter not set".into()))?;
                    staged = tempfile::Builder::new()
                        .prefix(&request.stage_prefix)
                        .rand_bytes(8)
                        .tempdir_in(parent)?;
                    staged.path()
                }
            };
            fs::write(
                path.join("mise.toml"),
                fresh_recipe(
                    &fs::read(checkout.join(&request.recipe))?,
                    path.file_name().unwrap().as_bytes(),
                ),
            )?;
            path
        } else {
            checkout
        };
        let manager_command = |cwd: &Path| {
            let mut cmd = Command::new(manager);
            cmd.current_dir(cwd).env("MISE_DATA_DIR", data);
            if hosted {
                let mut trusted = checkout.as_os_str().to_owned();
                trusted.push(":");
                trusted.push(directory);
                cmd.env("MISE_TRUSTED_CONFIG_PATHS", trusted);
            }
            cmd
        };
        let sdk = super::install_batch(
            rust,
            || {
                child(manager_command(checkout).args(["install", "rust"]), false)?;
                let cargo = child(
                    manager_command(checkout).args(["exec", "--", "rustup", "which", "cargo"]),
                    true,
                )?;
                let cargo_bytes = cargo.as_bytes();
                let directory_end = cargo_bytes
                    .iter()
                    .rposition(|b| *b == b'/')
                    .unwrap_or(cargo_bytes.len());
                let rustc = with_suffix(
                    OsString::from_vec(cargo_bytes[..directory_end].to_vec()),
                    "/rustc",
                )
                .into_os_string();
                Ok((cargo, rustc))
            },
            || {
                child(
                    manager_command(directory).arg("install").args(fallback),
                    false,
                )
                .map(|_| ())
            },
        )?;
        if let Some((cargo, rustc)) = sdk {
            tools.push(("cargo", Some(cargo)));
            tools.push(("rustc", Some(rustc)));
        }
        let bin = checkout.join(".chrono-harness/bin");
        fs::create_dir_all(&bin)?;
        for (name, fixed) in tools {
            let target = super::tool_target(fixed, || {
                child(manager_command(directory).args(["which", name]), true)
            })?;
            let link = bin.join(name);
            let old = fs::read_link(&link).ok();
            match binding(
                old.is_some(),
                old.as_ref().map(|p| p.as_os_str()) == Some(target.as_os_str()),
                link.exists(),
            ) {
                Link::Keep => (),
                Link::Reject => {
                    return Err(Failure::Error(format!(
                        "Cannot install {name}: .chrono-harness/bin/{name} already exists and is not a symlink"
                    )));
                }
                Link::Create => symlink(&target, &link)?,
                Link::Replace => {
                    let mut cmd = Command::new("ln");
                    child(cmd.arg("-sfn").arg(&target).arg(&link), false)?;
                }
            }
        }
        Ok(())
    }

    // verus-boundary 78ae78726c25c7aee08a888c98545b5ef1809424d0a31772da0fcaff71fb515c Decode the batch file and OS flags for declared and admit_request, render diagnostics and supply the admitted context to with_ci_manager.
    pub fn install(request_path: &Path, flags: &[OsString]) -> Result<u8, String> {
        let request: Request =
            serde_json::from_slice(&fs::read(request_path).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        use super::RequestState;
        let valid = super::declared(
            request.storage_override.as_bytes(),
            request.stage_prefix.as_bytes(),
            &request.tools,
            &request.components,
        );
        let state = super::admit_request(
            valid,
            || -> Result<_, String> {
                let checkout = env::current_dir().map_err(|e| e.to_string())?;
                let data = data_directory(&request.storage_override)?;
                let inside = checkout_storage(&data, &checkout)?;
                Ok(((checkout, data), inside))
            },
            flags.len(),
            flags.first().map_or(&[][..], |flag| flag.as_bytes()),
        )?;
        let ((checkout, data), rust) = match state {
            RequestState::Invalid => return Err("invalid batch installer declaration".into()),
            RequestState::Storage(inside, _) => {
                eprintln!(
                    "Choose a mise storage directory outside the checkout: {}",
                    inside.display()
                );
                return Ok(2);
            }
            RequestState::Flags(_) => {
                return Err("expected --with-rust or --with-rust=true|false".into());
            }
            RequestState::Ready(context, rust) => (context, rust),
        };
        with_ci_manager(
            &request.stage_prefix,
            Some(data.as_os_str()),
            |manager, stage, hosted, _| {
                super::batch_result(batch(
                    &request,
                    &checkout,
                    &data,
                    manager,
                    stage,
                    hosted,
                    install_rust(hosted, rust),
                ))
            },
        )
    }
}
