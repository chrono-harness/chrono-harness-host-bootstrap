//! Batch mise installation and storage admission for hosts that publish links after all installations.
use vstd::prelude::*;

verus! {
pub fn expand_link<T>(first:bool,target:T,suffix:T) -> (out:Option<(T,T)>)
    ensures out==if first {Some((target,suffix))} else {None},
{
    if first {Some((target,suffix))} else {None}
}

/// A stack keeps a link active while its target is being expanded. Its suffix
/// retires the marker before the next component is read.
pub fn schedule_link<T,I:FnOnce(&T)->bool,S:FnOnce()->T>(
    stack:&mut Vec<(T,Option<T>)>, next:T, target:Option<T>, insert:I, suffix:S,
) -> (out:Result<Option<T>,T>)
    requires insert.requires((&next,)), suffix.requires(()),
    ensures match target {
        None => out == Ok(Some(next)) && final(stack)@ == old(stack)@,
        Some(path) => match out {
            Ok(None) => insert.ensures((&next,),true) && exists|tail:T| #[trigger] suffix.ensures((),tail)
                && final(stack)@ == old(stack)@.push((tail,Some(next))).push((path,None)),
            Err(p) => p == next && insert.ensures((&next,),false) && final(stack)@ == old(stack)@,
            _ => false,
        },
    },
{
    let Some(path) = target else { return Ok(Some(next)); };
    let first = insert(&next);
    let tail = suffix();
    assert(suffix.ensures((),tail));
    let Some((target,rest)) = expand_link(first,path,tail) else { return Err(next); };
    stack.push((rest,Some(next)));
    stack.push((target,None));
    Ok(None)
}

pub fn resume_path<T,R:FnOnce(T)>(stack:&mut Vec<(T,Option<T>)>, remove:R) -> (out:Option<T>)
    requires forall|t:T| remove.requires((t,)),
    ensures if old(stack)@.len() == 0 { out == None && final(stack)@ == old(stack)@ }
        else {
            let last = old(stack)@.last();
            &&& final(stack)@ == old(stack)@.drop_last()
            &&& out == Some(last.0)
            &&& last.1.is_some() ==> remove.ensures((last.1.unwrap(),),())
        },
{
    let (path,finished) = stack.pop()?;
    if let Some(link) = finished { remove(link); }
    Some(path)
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

/// Native byte searches delimit one candidate. A line can receive at most
/// one refresh. On a mismatch resume immediately after the organization prefix.
pub struct RecipeMatch<'a> {
    pub prefix:&'a [u8],
    pub after_prefix:&'a [u8],
    pub through_url:&'a [u8],
    pub after_url:&'a [u8],
    pub asset:Option<&'a [u8]>,
}

pub fn refresh_segment<'a>(output:&mut Vec<u8>,line:&'a [u8],found:Option<RecipeMatch<'a>>,id:&[u8])
    -> (next:Option<&'a [u8]>)
    ensures match found {
        None => next == None && final(output)@ == old(output)@ + line@,
        Some(m) => if m.asset.is_some() && (forall|i:int| 0 <= i < m.asset.unwrap().len() ==>
            m.asset.unwrap()@[i] != 63 && m.asset.unwrap()@[i] != 35) {
            next == None && final(output)@ == old(output)@ + m.through_url@ + b"?request="@ + id@ + m.after_url@
        } else {
            next == Some(m.after_prefix) && final(output)@ == old(output)@ + m.prefix@
        },
    },
{
    let Some(m) = found else {
        output.extend_from_slice(line);
        return None;
    };
    if refresh_asset(output,m.through_url,m.prefix,m.asset,id) {
        output.extend_from_slice(m.after_url);
        None
    } else {
        Some(m.after_prefix)
    }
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

pub fn storage_path<T,H:FnOnce()->Option<T>>(source:Storage<T>, home:H)
    -> (out:Result<(T,&'static str),&'static str>)
    requires home.requires(()),
    ensures match source {
        Storage::Direct(path) => out == Ok((path,"")),
        Storage::Xdg(path) => out == Ok((path,"/mise")),
        Storage::Home => match out {
            Ok((path,suffix)) => home.ensures((),Some(path)) && suffix == "/.local/share/mise",
            Err(msg) => home.ensures((),None) && msg == "HOME: parameter not set",
        },
    },
{
    match source {
        Storage::Direct(path) => Ok((path,"")),
        Storage::Xdg(path) => Ok((path,"/mise")),
        Storage::Home => match home() {
            Some(path) => Ok((path,"/.local/share/mise")),
            None => Err("HOME: parameter not set"),
        },
    }
}

pub fn storage_roots<T:Copy>(data:T, installs:Option<T>, store:Option<T>, downloads:Option<T>,
    default_installs:T, default_downloads:T) -> (out:[T;4])
    ensures out[0] == data,
        out[1] == installs.unwrap_or(default_installs),
        out[2] == store.unwrap_or(out[1]),
        out[3] == downloads.unwrap_or(default_downloads),
{
    let root = installs.unwrap_or(default_installs);
    [data,root,store.unwrap_or(root),downloads.unwrap_or(default_downloads)]
}

pub fn dispatch_request<C,P,W:FnOnce(P),R:FnOnce(C,bool)->Result<u8,String>>(
    state:RequestState<C,P>, warn:W, run:R,
) -> (out:Result<u8,String>)
    requires forall|p:P| warn.requires((p,)), forall|c:C,r:bool| run.requires((c,r)),
    ensures match state {
        RequestState::Invalid => out.is_err() && out->Err_0@ == "invalid batch installer declaration"@,
        RequestState::Storage(p,_) => out == Ok(2u8) && warn.ensures((p,),()),
        RequestState::Flags(_) => out.is_err() && out->Err_0@ == "expected --with-rust or --with-rust=true|false"@,
        RequestState::Ready(c,r) => run.ensures((c,r),out),
    },
{
    match state {
        RequestState::Invalid => Err("invalid batch installer declaration".to_string()),
        RequestState::Storage(path,_) => { warn(path); Ok(2) },
        RequestState::Flags(_) => Err("expected --with-rust or --with-rust=true|false".to_string()),
        RequestState::Ready(context,rust) => run(context,rust),
    }
}

pub fn select_component<T,M:FnOnce()->String,S:FnOnce(T)>(
    source:Component<T>, missing:M, select:S,
) -> (out:Result<(),Failure>)
    requires missing.requires(()), forall|t:T| select.requires((t,)),
    ensures match source {
        Component::Missing => match out { Err(Failure::Error(msg)) => missing.ensures((),msg), _ => false },
        Component::Download => out == Ok(()),
        Component::Fixed(path) => out == Ok(()) && select.ensures((path,),()),
    },
{
    match source {
        Component::Missing => Err(Failure::Error(missing())),
        Component::Download => Ok(()),
        Component::Fixed(path) => { select(path); Ok(()) },
    }
}

pub fn prepare_tool<T,V:FnOnce(T)->Result<Admission,Failure>,I:FnOnce()->String,D:FnOnce()>(
    fixed:Option<T>, validate:V, invalid:I, download:D,
) -> (out:Result<(),Failure>)
    requires forall|p:T| validate.requires((p,)), invalid.requires(()), download.requires(()),
    ensures match fixed {
        None => out == Ok(()) && download.ensures((),()),
        Some(path) => match out {
            Ok(()) => validate.ensures((path,),Ok(Admission::Allowed)),
            Err(e) => validate.ensures((path,),Err(e)) || match e {
                Failure::Child(code) => code == 1 && validate.ensures((path,),Ok(Admission::Denied)),
                Failure::Error(msg) => validate.ensures((path,),Ok(Admission::Invalid)) && invalid.ensures((),msg),
            },
        },
    },
{
    let Some(path) = fixed else { download(); return Ok(()); };
    match validate(path)? {
        Admission::Invalid => Err(Failure::Error(invalid())),
        Admission::Denied => Err(Failure::Child(1)),
        Admission::Allowed => Ok(()),
    }
}

pub fn install_directory<T:Copy,E,A:FnOnce()->Result<T,E>,W:FnOnce(T)->Result<(),E>>(
    hosted:bool, checkout:T, stage:Option<T>, allocate:A, write:W,
) -> (out:Result<T,E>)
    requires allocate.requires(()), forall|path:T| write.requires((path,)),
    ensures if !hosted { out == Ok(checkout) } else {
        match out {
            Ok(path) => write.ensures((path,),Ok(())) && (if stage.is_some() { stage == Some(path) }
                else { allocate.ensures((),Ok(path)) }),
            Err(e) => match stage {
                Some(path) => write.ensures((path,),Err(e)),
                None => allocate.ensures((),Err(e)) || exists|path:T|
                    #[trigger] allocate.ensures((),Ok(path)) && write.ensures((path,),Err(e)),
            },
        }
    },
{
    if !hosted { return Ok(checkout); }
    let path = match stage {
        Some(path) => path,
        None => {
            let path = allocate()?;
            assert(allocate.ensures((),Ok(path)));
            path
        },
    };
    write(path)?;
    Ok(path)
}

pub fn publish_link<R:FnOnce()->String,C:FnOnce()->Result<(),Failure>,L:FnOnce()->Result<(),Failure>>(
    action:Link, reject:R, create:C, replace:L,
) -> (out:Result<(),Failure>)
    requires reject.requires(()), create.requires(()), replace.requires(()),
    ensures match action {
        Link::Keep => out == Ok(()),
        Link::Reject => match out { Err(Failure::Error(msg)) => reject.ensures((),msg), _ => false },
        Link::Create => create.ensures((),out),
        Link::Replace => replace.ensures((),out),
    },
{
    match action {
        Link::Keep => Ok(()),
        Link::Reject => Err(Failure::Error(reject())),
        Link::Create => create(),
        Link::Replace => replace(),
    }
}

pub fn trust_stage<T,F:FnOnce(T)->T>(hosted:bool, command:T, configure:F) -> (out:T)
    requires configure.requires((command,)),
    ensures if hosted { configure.ensures((command,),out) } else { out == command },
{
    if hosted { configure(command) } else { command }
}

pub fn cargo_directory(path:&[u8]) -> (end:usize)
    ensures end <= path.len(), end < path.len() ==> path@[end as int] == 47,
        forall|i:int| 0 <= i < path.len() && path@[i] == 47 ==> i <= end && end < path.len(),
{
    let mut i = path.len();
    while i > 0
        invariant i <= path.len(), forall|j:int| i <= j < path.len() ==> path@[j] != 47,
        decreases i,
    {
        i -= 1;
        if path[i] == 47 { return i; }
    }
    path.len()
}

pub fn append_sdk<'a,T>(tools:&mut Vec<(&'a str,Option<T>)>, sdk:Option<(T,T)>)
    ensures final(tools)@ == match sdk {
        None => old(tools)@,
        Some((cargo,rustc)) => old(tools)@.push(("cargo",Some(cargo))).push(("rustc",Some(rustc))),
    },
{
    if let Some((cargo,rustc)) = sdk {
        tools.push(("cargo",Some(cargo)));
        tools.push(("rustc",Some(rustc)));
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
    use super::{Failure, binding, install_rust};
    use crate::{
        template::{command_path_end, component_path, with_ci_manager},
        verified_bindings::native_policy::shell_exit,
    };
    use serde::Deserialize;
    use std::{
        collections::HashSet,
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

    // verus-boundary 8946598e570d6783b47692f93aefdcead92404401be988181faf96bdd10db5c8 Read OS variables for storage and storage_path and append the selected suffix.
    fn data_directory(name: &str) -> Result<PathBuf, String> {
        let custom = nonempty(name);
        let mise = nonempty("MISE_DATA_DIR");
        let xdg = nonempty("XDG_DATA_HOME");
        let (path, suffix) =
            super::storage_path(super::storage(custom, mise, xdg), || env::var_os("HOME"))?;
        Ok(with_suffix(path, suffix))
    }

    // Expand each existing symbolic link before traversing subsequent components,
    // including .. following a link. Absent suffixes still select a storage path.
    // verus-boundary 5d8039472b921a8c662e4fbfaca60a52c1cf23bae8f4bf970599cd778d24d17a Read path components, symlink targets and active set membership for resume_path and schedule_link.
    fn resolved(path: &Path, checkout: &Path) -> io::Result<PathBuf> {
        let mut current = checkout.to_owned();
        let mut remaining = vec![(path.to_owned(), None)];
        let mut expanding = HashSet::new();
        while let Some(path) = super::resume_path(&mut remaining, |link| {
            expanding.remove(&link);
        }) {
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
                        let target = fs::read_link(&next).ok();
                        let Some(ordinary) = super::schedule_link(
                            &mut remaining,
                            next,
                            target,
                            |link| expanding.insert(link.clone()),
                            || parts.as_path().to_owned(),
                        )
                        .map_err(|link| {
                            io::Error::other(format!("too many symbolic links: {}", link.display()))
                        })?
                        else {
                            break;
                        };
                        current = ordinary;
                    }
                    Component::Prefix(_) => unreachable!(),
                }
            }
        }
        Ok(current)
    }

    // verus-boundary f0671e81786a1b0c5b60f986ac019b4834d304e54293c8cb7faf5ebcb292942c Read overrides and supply resolved path observations for storage_roots and storage_conflict.
    fn checkout_storage(data: &Path, checkout: &Path) -> Result<Option<PathBuf>, String> {
        let installs = nonempty("MISE_INSTALLS_DIR").map(PathBuf::from);
        let store = nonempty("MISE_INSTALL_STORE_DIR").map(PathBuf::from);
        let downloads = nonempty("MISE_DOWNLOADS_DIR").map(PathBuf::from);
        let default_installs = data.join("installs");
        let default_downloads = data.join("downloads");
        let paths = super::storage_roots(
            data,
            installs.as_deref(),
            store.as_deref(),
            downloads.as_deref(),
            &default_installs,
            &default_downloads,
        );
        super::storage_conflict(|i| {
            let target = resolved(paths[i], checkout).map_err(|e| e.to_string())?;
            let inside = target.starts_with(checkout);
            Ok((target, inside))
        })
    }

    // The caller's public hosted recipe refreshes organization release redirects only.
    // verus-boundary 6be2f7646316ead52f477d31116c65ecb8e9d45ccdde2f5e991c73e564bd901d Locate line, URL, quote and release path slices for refresh_segment.
    fn fresh_recipe(source: &[u8], id: &[u8]) -> Vec<u8> {
        const PREFIX: &[u8] = b"url = \"https://github.com/chrono-harness/";
        const DOWNLOAD: &[u8] = b"/releases/download/";
        let mut out = Vec::with_capacity(source.len());
        for original in source.split_inclusive(|b| *b == b'\n') {
            let mut remaining = Some(original);
            while let Some(line) = remaining {
                let found = line
                    .windows(PREFIX.len())
                    .position(|bytes| bytes == PREFIX)
                    .and_then(|start| {
                        let after = start + PREFIX.len();
                        let end = after + line[after..].iter().position(|b| *b == b'"')?;
                        let url = &line[after..end];
                        let asset = url
                            .windows(DOWNLOAD.len())
                            .rposition(|bytes| bytes == DOWNLOAD)
                            .map(|offset| &url[offset + DOWNLOAD.len()..]);
                        Some(super::RecipeMatch {
                            prefix: &line[..after],
                            after_prefix: &line[after..],
                            through_url: &line[..end],
                            after_url: &line[end..],
                            asset,
                        })
                    });
                remaining = super::refresh_segment(&mut out, line, found, id);
            }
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

    // verus-boundary 8a2ce0274063c8f0b1e8efa10591869307c1ef4b509e60d4c56a655432609cf8 Map tools, inspect paths and execute directory, command and link effects through prepare_tool, install_directory, install_batch and publish_link.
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
            super::select_component(
                super::component(hosted, nonempty(variable)),
                || format!("{variable}: missing fixed {name} from the installation Action"),
                |path| {
                    selected.insert(name, path);
                },
            )?;
        }
        for name in &request.tools {
            tools.push((name.as_str(), selected.remove(name)));
        }
        for (name, fixed) in &tools {
            super::prepare_tool(
                fixed.as_ref(),
                |path| {
                    let mut prefix = nonempty("RUNNER_TEMP")
                        .ok_or_else(|| Failure::Error("RUNNER_TEMP: missing runner temp".into()))?;
                    prefix.push("/chrono-component.");
                    let valid = component_path(
                        path.as_bytes(),
                        prefix.as_bytes(),
                        format!("/{name}").as_bytes(),
                    );
                    Ok(super::executable(valid, || {
                        rustix::fs::access(Path::new(path), rustix::fs::Access::EXEC_OK).is_ok()
                    }))
                },
                || format!("Invalid verified {name} path"),
                || fallback.push(format!("http:{name}")),
            )?;
        }
        let mut staged = None;
        let directory = super::install_directory(
            hosted,
            checkout,
            stage,
            || {
                let parent = env::var_os("RUNNER_TEMP")
                    .ok_or_else(|| Failure::Error("RUNNER_TEMP: parameter not set".into()))?;
                let dir = tempfile::Builder::new()
                    .prefix(&request.stage_prefix)
                    .rand_bytes(8)
                    .tempdir_in(parent)?;
                Ok::<_, Failure>(staged.insert(dir).path())
            },
            |path| {
                fs::write(
                    path.join("mise.toml"),
                    fresh_recipe(
                        &fs::read(checkout.join(&request.recipe))?,
                        path.file_name().unwrap().as_bytes(),
                    ),
                )?;
                Ok(())
            },
        )?;
        let manager_command = |cwd: &Path| {
            let mut cmd = Command::new(manager);
            cmd.current_dir(cwd).env("MISE_DATA_DIR", data);
            super::trust_stage(hosted, cmd, |mut cmd| {
                let mut trusted = checkout.as_os_str().to_owned();
                trusted.push(":");
                trusted.push(directory);
                cmd.env("MISE_TRUSTED_CONFIG_PATHS", trusted);
                cmd
            })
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
                let directory_end = super::cargo_directory(cargo_bytes);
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
        super::append_sdk(&mut tools, sdk);
        let bin = checkout.join(".chrono-harness/bin");
        fs::create_dir_all(&bin)?;
        for (name, fixed) in tools {
            let target = super::tool_target(fixed, || {
                child(manager_command(directory).args(["which", name]), true)
            })?;
            let link = bin.join(name);
            let old = fs::read_link(&link).ok();
            super::publish_link(
                binding(
                    old.is_some(),
                    old.as_ref().map(|p| p.as_os_str()) == Some(target.as_os_str()),
                    link.exists(),
                ),
                || {
                    format!(
                        "Cannot install {name}: .chrono-harness/bin/{name} already exists and is not a symlink"
                    )
                },
                || symlink(&target, &link).map_err(Failure::from),
                || {
                    let mut cmd = Command::new("ln");
                    child(cmd.arg("-sfn").arg(&target).arg(&link), false).map(|_| ())
                },
            )?;
        }
        Ok(())
    }

    // verus-boundary e53a598fc0b35f5f2f1100fe46ce26fc8872b94789c794846d178f78505727cb Decode the request, provide path observations to admit_request and supply diagnostics and the manager to dispatch_request.
    pub fn install(request_path: &Path, flags: &[OsString]) -> Result<u8, String> {
        let request: Request =
            serde_json::from_slice(&fs::read(request_path).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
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
        super::dispatch_request(
            state,
            |inside| {
                eprintln!(
                    "Choose a mise storage directory outside the checkout: {}",
                    inside.display()
                )
            },
            |(checkout, data), rust| {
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
            },
        )
    }
}
