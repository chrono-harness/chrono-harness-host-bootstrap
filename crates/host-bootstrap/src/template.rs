//! Bind a green-template checkout to its own GitHub identity and selected products.
#[cfg(verus_keep_ghost)]
use super::{
    artifact_identity::{equal_bytes, equal_text},
    byte_prefix, ci_manager,
    hosted_setup::needs_package,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::{
    artifact_identity::{equal_bytes, equal_text},
    byte_prefix, ci_manager,
    hosted_setup::needs_package,
};
use vstd::prelude::*;

verus! {

pub fn admitted_origin<'a,F:FnOnce()->String>(valid:bool,path:&'a str,invalid:F)
    -> (out:Result<&'a str,String>)
    requires invalid.requires(()),
    ensures if valid { out == Ok(path) } else { out.is_err() && invalid.ensures((),out->Err_0) },
{
    if valid { Ok(path) } else { Err(invalid()) }
}

pub fn when_present<T,E,F:FnOnce(T)->Result<(),E>>(item:Option<T>, apply:F) -> (out:Result<(),E>)
    requires forall|t:T| apply.requires((t,)),
    ensures match item { Some(t) => apply.ensures((t,),out), None => out == Ok(()) },
{
    match item { Some(t) => apply(t), None => Ok(()) }
}

pub fn bind_check<T,E,F:FnOnce()->E,A:FnOnce(T)>(
    check:T, empty:bool, matched:bool, present:bool, invalid:F, append:A,
) -> (out:Result<(),E>)
    requires invalid.requires(()), append.requires((check,)),
    ensures if empty { out.is_err() && invalid.ensures((),out->Err_0) }
        else { out == Ok(()) && (matched && !present ==> append.ensures((check,),())) },
{
    if include_check(empty,matched,present,invalid)? { append(check); }
    Ok(())
}

pub fn load_policies<T,D:FnOnce(T)->Result<(),String>,P:FnOnce(T)->Result<(),String>,U:FnOnce()->String>(
    kind:ConfigKind, paths:T, direct:D, platforms:P, unsupported:U,
) -> (out:Result<(),String>)
    requires direct.requires((paths,)), platforms.requires((paths,)), unsupported.requires(()),
    ensures match kind {
        ConfigKind::Direct => direct.ensures((paths,),out),
        ConfigKind::Platforms => platforms.ensures((paths,),out),
        ConfigKind::Missing => out.is_err() && out->Err_0@ == "missing platform configurations"@,
        ConfigKind::Unsupported => out.is_err() && unsupported.ensures((),out->Err_0),
    },
{
    match kind {
        ConfigKind::Direct => direct(paths),
        ConfigKind::Platforms => platforms(paths),
        ConfigKind::Missing => Err("missing platform configurations".to_string()),
        ConfigKind::Unsupported => Err(unsupported()),
    }
}

pub fn require_target(target:Option<String>) -> (out:Result<String,String>)
    ensures match target {
        Some(branch) => out == Ok(branch),
        None => out.is_err() && out->Err_0@ == "source template requires a registered workflow target"@,
    },
{
    match target {
        Some(branch) => Ok(branch),
        None => Err("source template requires a registered workflow target".to_string()),
    }
}

pub fn check_output<F:FnOnce()->String>(pr:bool,answers:bool,overlap:F) -> (out:Result<(),String>)
    requires overlap.requires(()),
    ensures if pr || answers { out.is_err() && overlap.ensures((),out->Err_0) } else { out == Ok(()) },
{
    if separate_output(pr,answers) { Ok(()) } else { Err(overlap()) }
}

pub fn publish_setup<T,E,F:FnOnce(Vec<T>)->Result<(),E>>(plan:Result<Vec<T>,E>,apply:F)
    -> (out:Result<(),E>)
    requires forall|changes:Vec<T>| apply.requires((changes,)),
    ensures match plan { Err(e) => out == Err(e), Ok(changes) => apply.ensures((changes,),out) },
{
    apply(plan?)
}

pub fn event_path<T,F:FnOnce()->Option<T>>(ci:bool,read:F) -> (out:Option<T>)
    requires read.requires(()),
    ensures if ci { read.ensures((),out) } else { out == None },
{
    if ci { read() } else { None }
}

pub fn storage_link_rows(enabled:bool) -> (out:Option<([bool;2],[(bool,bool);4])>)
    ensures out.is_some() == enabled,
        enabled ==> out.unwrap().0@ == seq![false,true]
            && out.unwrap().1@ == seq![(false,false),(false,true),(true,false),(true,true)],
{
    if enabled { Some(([false,true],[(false,false),(false,true),(true,false),(true,true)])) }
    else { None }
}

pub fn configure_path<C,P,F:FnOnce(C,P)->C>(command:C,path:Option<P>,set:F) -> (out:C)
    requires forall|p:P| set.requires((command,p)),
    ensures match path { None => out == command, Some(p) => set.ensures((command,p),out) },
{
    match path { Some(p) => set(command,p), None => command }
}

pub fn entry_failure<P,T,E,S:FnOnce(&P)->Option<P>,F:FnOnce(P,&'static str,u8)->T,X:FnOnce()->E>(
    program:P, failure:Option<(bool,&'static str,u8)>, search:S, render:F, error:X,
) -> (out:Result<T,E>)
    requires search.requires((&program,)), error.requires(()),
        forall|p:P,r:&'static str,c:u8| render.requires((p,r,c)),
    ensures match failure {
        None => out.is_err() && error.ensures((),out->Err_0),
        Some((lookup,reason,code)) => out.is_ok() && (
            ((!lookup || search.ensures((&program,),None)) && render.ensures((program,reason,code),out->Ok_0))
            || (lookup && exists|p:P| #[trigger] search.ensures((&program,),Some(p))
                && render.ensures((p,reason,code),out->Ok_0))
        ),
    },
{
    let Some((lookup,reason,code)) = failure else { return Err(error()); };
    if lookup {
        if let Some(path) = search(&program) {
            assert(search.ensures((&program,),Some(path)));
            return Ok(render(path,reason,code));
        }
    }
    Ok(render(program,reason,code))
}

pub fn refresh_command<C,T,O,F:FnOnce(C,T)->O,D:FnOnce(C)->O>(cmd:C, filter:Option<T>, pipe:F, direct:D)
    -> (out:O)
    requires forall|f:T| pipe.requires((cmd,f)), direct.requires((cmd,)),
    ensures match filter {
        Some(f) => pipe.ensures((cmd,f),out),
        None => direct.ensures((cmd,),out),
    },
{
    match filter { Some(f) => pipe(cmd,f), None => direct(cmd) }
}

pub fn filter_names<T,F:FnOnce()->T,G:FnOnce()->T>(common:bool, grouped:F, separate:G) -> (out:T)
    requires grouped.requires(()), separate.requires(()),
    ensures if common { grouped.ensures((),out) } else { separate.ensures((),out) },
{
    if common { grouped() } else { separate() }
}

pub fn component_directory<T>(recipe:bool,stage:Option<T>,cwd:T) -> (out:T)
    ensures out == if recipe && stage.is_some() { stage.unwrap() } else { cwd },
{
    if recipe { stage.unwrap_or(cwd) } else { cwd }
}

pub fn optional_step<T,E,F:FnOnce(T)->Result<u8,E>>(step:Option<T>, run:F) -> (out:Result<u8,E>)
    requires forall|v:T| run.requires((v,)),
    ensures match step { None => out == Ok(0u8), Some(v) => run.ensures((v,),out) },
{
    match step { None => Ok(0), Some(v) => run(v) }
}

/// Only staging retains the installer for a later call. Existing managers
/// return their actual status, including a successful early exit.
pub fn start_manager<I,R:FnOnce(I)->Result<u8,String>>(choice:Manager,install:I,existing:R)
    -> (out:Result<Result<I,u8>,String>)
    requires existing.requires((install,)),
    ensures match choice {
        Manager::Reject => out.is_err() && out->Err_0@ == "Install mise and run mise trust in the checkout"@,
        Manager::Stage => out == Ok(Ok(install)),
        Manager::Existing => match out {
            Err(e) => existing.ensures((install,),Err(e)),
            Ok(Err(code)) => existing.ensures((install,),Ok(code)),
            _ => false,
        },
    },
{
    match choice {
        Manager::Reject => Err("Install mise and run mise trust in the checkout".to_string()),
        Manager::Existing => Ok(Err(existing(install)?)),
        Manager::Stage => Ok(Ok(install)),
    }
}

pub fn stage_location<T,P,M:FnOnce()->u8,S:FnOnce(T)->Result<Result<P,u8>,String>,N:FnOnce(T)->Result<P,String>>(
    temp:Option<T>,public:bool,recipe:bool,missing:M,shell:S,native:N,
) -> (out:Result<Result<P,u8>,String>)
    requires missing.requires(()), forall|t:T| shell.requires((t,)), forall|t:T| native.requires((t,)),
    ensures match temp {
        None => if public { out.is_ok() && out->Ok_0.is_err() && missing.ensures((),out->Ok_0->Err_0) }
            else { out.is_err() && out->Err_0@ == "RUNNER_TEMP: parameter not set"@ },
        Some(t) => if public || recipe { shell.ensures((t,),out) } else { match out {
            Ok(Ok(p)) => native.ensures((t,),Ok(p)),
            Err(e) => native.ensures((t,),Err(e)),
            _ => false,
        }},
    },
{
    match fixed_temp(temp,public,missing)? {
        Err(code) => Ok(Err(code)),
        Ok(t) => if public || recipe { shell(t) } else { Ok(Ok(native(t)?)) },
    }
}

pub fn accept_stage<T,E,F:FnOnce()->Result<T,E>>(success:bool,status:u8,validate:F)
    -> (out:Result<Result<T,u8>,E>)
    requires validate.requires(()),
    ensures if !success { out == Ok(Err(status)) } else { match out {
        Ok(Ok(p)) => validate.ensures((),Ok(p)),
        Err(e) => validate.ensures((),Err(e)),
        _ => false,
    }},
{
    if !success { return Ok(Err(status)); }
    Ok(Ok(validate()?))
}

pub fn refreshed_manager<I,R:FnOnce(I)->Result<u8,String>>(decision:Result<bool,u8>,install:I,existing:R)
    -> (out:Result<Result<I,u8>,String>)
    requires existing.requires((install,)),
    ensures match decision {
        Err(status) => out == Ok(Err(status)),
        Ok(false) => out == Ok(Ok(install)),
        Ok(true) => match out {
            Ok(Err(code)) => existing.ensures((install,),Ok(code)),
            Err(e) => existing.ensures((install,),Err(e)),
            _ => false,
        },
    },
{
    match decision {
        Err(code) => Ok(Err(code)),
        Ok(true) => start_manager(Manager::Existing,install,existing),
        Ok(false) => Ok(Ok(install)),
    }
}

pub fn manager_asset<T,E,F:FnOnce()->Result<T,E>>(early:Option<T>,lookup:F) -> (out:Result<T,E>)
    requires lookup.requires(()),
    ensures match early { Some(asset) => out == Ok(asset), None => lookup.ensures((),out) },
{
    match early { Some(asset) => Ok(asset), None => lookup() }
}

pub fn set_manager_mode<E,F:FnOnce()->Result<u8,E>,N:FnOnce()->Result<(),E>>(public:bool,chmod:F,native:N)
    -> (out:Result<u8,E>)
    requires chmod.requires(()), native.requires(()),
    ensures if public { chmod.ensures((),out) } else { match out {
        Err(e) => native.ensures((),Err(e)),
        Ok(code) => code == 0 && native.ensures((),Ok(())),
    }},
{
    if public { chmod() } else { native()?; Ok(0) }
}

pub fn download_flags<'a>(data:bool,url:&'a str) -> (out:Vec<&'a str>)
    ensures out@ == if data { seq!["-fsSL",url,"-o"] }
        else { seq!["--fail","--silent","--show-error","--location",url,"--output"] },
{
    if data { vec!["-fsSL",url,"-o"] }
    else { vec!["--fail","--silent","--show-error","--location",url,"--output"] }
}

pub fn active_line(component:bool, prior:u32, current:u32) -> (out:u32)
    ensures out == if component { current } else { prior },
{
    if component { current } else { prior }
}

pub fn export_directory<T,F:FnOnce()->Option<T>>(component:bool,recipe:bool,hosted:bool,old_path:Option<T>,cwd:F)
    -> (out:Option<T>)
    requires cwd.requires(()),
    ensures if component && !recipe && hosted { cwd.ensures((),out) } else { out == old_path },
{
    if component && !recipe && hosted { cwd() } else { old_path }
}

pub fn optional_refresh<T,E,F:FnOnce(T)->Result<Result<bool,u8>,E>>(recipe:Option<T>,run:F)
    -> (out:Result<Result<bool,u8>,E>)
    requires forall|r:T| run.requires((r,)),
    ensures match recipe { None => out == Ok(Ok(false)), Some(r) => run.ensures((r,),out) },
{
    match recipe { None => Ok(Ok(false)), Some(r) => run(r) }
}

pub fn request_url(mut url:String, filtered:bool, request:&str) -> (out:String)
    ensures out@ == if filtered { url@ + "?request="@ + request@ } else { url@ },
{
    if filtered {
        url.push_str("?request=");
        url.push_str(request);
    }
    url
}

pub fn fixed_selection<F:FnOnce()->bool>(switched:bool,hosted:bool,read:F) -> (fixed:bool)
    requires read.requires(()),
    ensures if switched { read.ensures((),fixed) } else { fixed == hosted },
{
    if switched { read() } else { hosted }
}

pub fn tool_declaration<'a,F:FnOnce()->String>(pair:Option<(&'a str,&'a str)>,invalid:F)
    -> (out:Result<(&'a str,&'a str),String>)
    requires invalid.requires(()),
    ensures match pair {
        None => out == Ok(("","")),
        Some((name,variable)) => if token(vstd::utf8::encode_utf8(name@),Token::Name) &&
            vstd::utf8::encode_utf8(name@)[0]!=45 && token(vstd::utf8::encode_utf8(variable@),Token::Variable) {
            out == Ok((name,variable))
        } else { out.is_err() && invalid.ensures((),out->Err_0) },
    },
{
    let Some((name,variable))=pair else { return Ok(("","")); };
    if valid_declaration(name.as_bytes(),variable.as_bytes()) { Ok((name,variable)) }
    else { Err(invalid()) }
}

pub fn link_source<T,F:FnOnce()->Result<Result<T,u8>,String>,G:FnOnce()->Result<Result<T,u8>,String>>(
    fixed:bool,mapped:bool,output:F,manager:G,
) -> (out:Result<Result<T,u8>,String>)
    requires output.requires(()), manager.requires(()),
    ensures if fixed && mapped { output.ensures((),out) } else { manager.ensures((),out) },
{
    if use_component_output(fixed,mapped) { output() } else { manager() }
}

pub fn missing_output<F:FnOnce(u32)->u8,E:FnOnce()->String>(
    component:Option<(u32,bool)>,public_line:Option<u32>,mac:bool,report:F,error:E,
) -> (out:Result<u8,String>)
    requires forall|line:u32| report.requires((line,)), error.requires(()),
    ensures match component {
        Some((line,trap)) => out.is_ok() && (exists|code:u8| #[trigger] report.ensures((line,),code)
            && out == Ok(if mac && trap { 0u8 } else { code })),
        None => match public_line {
            Some(line) => out.is_ok() && report.ensures((line,),out->Ok_0),
            None => out.is_err() && error.ensures((),out->Err_0),
        },
    },
{
    if let Some((line,trap))=component {
        let code=report(line);
        assert(report.ensures((line,),code));
        return Ok(fixed_output_status(mac,trap,code));
    }
    match public_line { Some(line) => Ok(report(line)), None => Err(error()) }
}

pub fn admit_fixed<T,I:FnOnce()->String,D:FnOnce()>(state:FixedTool,value:T,invalid:I,denied:D)
    -> (out:Result<Result<T,u8>,String>)
    requires invalid.requires(()), denied.requires(()),
    ensures match state {
        FixedTool::Invalid => out.is_err() && invalid.ensures((),out->Err_0),
        FixedTool::NotExecutable => out == Ok(Err(1u8)) && denied.ensures((),()),
        FixedTool::Use => out == Ok(Ok(value)),
    },
{
    match state {
        FixedTool::Invalid => Err(invalid()),
        FixedTool::NotExecutable => { denied(); Ok(Err(1)) },
        FixedTool::Use => Ok(Ok(value)),
    }
}

pub fn path_diagnostic<'a>(mac:bool,missing:bool,reason:&'a str) -> (out:(u8,&'static str,&'a str))
    ensures out == if mac { (1u8,"",reason) }
        else { (2u8,"cannot create ",if missing { "Directory nonexistent" } else { reason }) },
{
    if mac { (1,"",reason) }
    else { (2,"cannot create ",if missing { "Directory nonexistent" } else { reason }) }
}

pub fn publish_path<T,E,F:FnOnce(T)->Result<u8,E>>(linked:Result<u8,E>,path:Option<T>,append:F)
    -> (out:Result<Option<u8>,E>)
    requires forall|t:T| append.requires((t,)),
    ensures match linked {
        Err(e) => out == Err(e),
        Ok(0) => match path {
            None => out == Ok(None),
            Some(t) => match out {
                Err(e) => append.ensures((t,),Err(e)),
                Ok(None) => append.ensures((t,),Ok(0u8)),
                Ok(Some(code)) => code != 0 && append.ensures((t,),Ok(code)),
            },
        },
        Ok(code) => out == Ok(Some(code)),
    },
{
    let code=linked?;
    if code != 0 { return Ok(Some(code)); }
    let status=optional_step(path,append)?;
    if status == 0 { Ok(None) } else { Ok(Some(status)) }
}

/// Some(0) still terminates a tool sequence. Only None may bind rustc.
pub fn finish_links<T,E,B:FnOnce(T)->Result<u8,E>,D:FnOnce()>(
    sequence:Result<Option<u8>,E>,binding:Option<T>,bind:B,done:D,
) -> (out:Result<u8,E>)
    requires forall|t:T| bind.requires((t,)), done.requires(()),
    ensures match sequence {
        Err(e) => out == Err(e),
        Ok(Some(code)) => out == Ok(code),
        Ok(None) => match binding {
            None => out == Ok(0u8) && done.ensures((),()),
            Some(t) => bind.ensures((t,),out) && (out == Ok(0u8) ==> done.ensures((),())),
        },
    },
{
    if let Some(code)=sequence? { return Ok(code); }
    let code=optional_step(binding,bind)?;
    if code == 0 { done(); }
    Ok(code)
}

pub fn compiler_link<E,F:FnOnce()->Result<u8,E>>(success:bool,code:u8,link:F) -> (out:Result<u8,E>)
    requires link.requires(()),
    ensures if success { link.ensures((),out) } else { out == Ok(code) },
{
    if success { link() } else { Ok(code) }
}

pub fn fixed_temp<T,F:FnOnce()->u8>(temp:Option<T>,public:bool,missing:F)
    -> (out:Result<Result<T,u8>,String>)
    requires missing.requires(()),
    ensures match temp {
        Some(path) => out == Ok(Ok(path)),
        None => if public { out.is_ok() && out->Ok_0.is_err() && missing.ensures((),out->Ok_0->Err_0) }
            else { out.is_err() && out->Err_0@ == "RUNNER_TEMP: parameter not set"@ },
    },
{
    match temp {
        Some(path) => Ok(Ok(path)),
        None => if public { Ok(Err(missing())) } else { Err("RUNNER_TEMP: parameter not set".to_string()) },
    }
}

pub fn origin_parts<'a>(url:Option<Option<(&'a str,&'a str)>>, scp:Option<(&'a str,&'a str)>)
    -> (out:Option<(&'a str,&'a str)>)
    ensures out == match url { Some(pair) => pair, None => scp },
{ match url { Some(pair) => pair, None => scp } }

pub fn stage_after_refresh<E,F:FnOnce()->Result<u8,E>>(refresh:Result<u8,E>, prepare:F, existing:bool)
    -> (out:Result<Result<bool,u8>,E>)
    requires prepare.requires(()),
    ensures match refresh {
        Err(e) => out == Err(e),
        Ok(0) => match out {
            Err(e) => prepare.ensures((),Err::<u8,E>(e)),
            Ok(Err(code)) => code!=0 && prepare.ensures((),Ok::<u8,E>(code)),
            Ok(Ok(use_installed)) => use_installed == existing && prepare.ensures((),Ok::<u8,E>(0u8)),
        },
        Ok(code) => out == Ok(Err(code)),
    },
{
    let code=on_success(refresh,prepare)?;
    if code==0 { Ok(Ok(existing)) } else { Ok(Err(code)) }
}

pub fn same_directory(dev:u64,inode:u64,actual_dev:u64,actual_inode:u64) -> (same:bool)
    ensures same == (dev == actual_dev && inode == actual_inode),
{ dev == actual_dev && inode == actual_inode }

pub fn diagnostic_line(registered:bool,tool:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == registered, out.is_err() ==> out->Err_0@ == "missing CI diagnostic line for "@ + tool@,
{
    if registered { return Ok(()); }
    let mut msg="missing CI diagnostic line for ".to_string();
    msg.push_str(tool);
    Err(msg)
}



#[verifier::prophetic]
pub open spec fn linked<E,F:Fn(usize)->Result<Option<u8>,E>>(step:F, i:usize) -> bool {
    exists|r:Result<Option<u8>,E>| #[trigger] step.ensures((i,),r) && r.is_ok() && r->Ok_0.is_none()
}

/// An explicit exit, including zero from a public shell trap, ends the tool loop.
pub fn link_sequence<E,F:Fn(usize)->Result<Option<u8>,E>>(count:usize,step:F) -> (out:Result<Option<u8>,E>)
    requires forall|i:usize| i<count ==> step.requires((i,)),
    ensures if out.is_ok() && out->Ok_0.is_none() {
        forall|j:usize| j<count ==> linked(step,j)
    } else { exists|i:usize| i<count && #[trigger] step.ensures((i,),out)
        && forall|j:usize| j<i ==> linked(step,j) },
{
    let mut i=0;
    while i<count
        invariant i<=count, forall|j:usize| j<count ==> step.requires((j,)),
            forall|j:usize| j<i ==> linked(step,j),
        decreases count-i,
    {
        let state=step(i);
        if let Ok(None)=state { assert(linked(step,i)); }
        else { return state; }
        i+=1;
    }
    Ok(None)
}

pub fn resolve_tool<E,I,W>(ready:bool, bytes:Vec<u8>, install:I, which:W)
    -> (out:Result<Result<Vec<u8>,u8>,E>)
    where I:FnOnce()->Result<u8,E>, W:FnOnce()->Result<(bool,u8,Vec<u8>),E>,
    requires install.requires(()),which.requires(()),
    ensures if ready { out == Ok(Ok(bytes)) }
        else {
            (out.is_err() && install.ensures((),Err::<u8,E>(out->Err_0))) ||
            (out.is_ok() && out->Ok_0.is_err() && out->Ok_0->Err_0 != 0
                && install.ensures((),Ok::<u8,E>(out->Ok_0->Err_0))) ||
            (install.ensures((),Ok::<u8,E>(0u8)) && (
                (out.is_err() && which.ensures((),Err::<(bool,u8,Vec<u8>),E>(out->Err_0))) ||
                exists|v:(bool,u8,Vec<u8>)| #[trigger] which.ensures((),Ok::<(bool,u8,Vec<u8>),E>(v)) &&
                    out == if v.0 { Ok(Ok(v.2)) } else { Ok(Err(v.1)) }
            ))
        },
{
    if ready { return Ok(Ok(bytes)); }
    let status=install()?;
    if status!=0 { return Ok(Err(status)); }
    let (ok,exit,path)=which()?;
    if ok { Ok(Ok(path)) } else { Ok(Err(exit)) }
}

#[derive(Debug,PartialEq,Eq)]
pub enum FixedTool { Invalid, NotExecutable, Use }

pub fn fixed_tool<F:FnOnce()->bool>(path:&[u8],prefix:&[u8],suffix:&[u8],access:F) -> (out:FixedTool)
    requires access.requires(()),
    ensures (out is Invalid) == !(prefix.len()+suffix.len()<=path.len()
        && path@.take(prefix.len() as int)==prefix@
        && path@.skip(path.len() as int - suffix.len() as int)==suffix@),
        out !is Invalid ==> access.ensures((),out is Use),
{
    if !component_path(path,prefix,suffix) { FixedTool::Invalid }
    else if !access() { FixedTool::NotExecutable }
    else { FixedTool::Use }
}



#[derive(Debug,PartialEq,Eq)]
pub enum Manager { Reject, Existing, Stage }

pub fn choose_manager(available:bool,hosted:bool,recipe:bool) -> (choice:Manager)
    ensures (choice is Reject) == (!available && !hosted),
        (choice is Existing) == (available && !(hosted && recipe)),
        (choice is Stage) == (hosted && (!available || recipe)),
{
    let mode=ci_manager(available,hosted);
    proof {
        reveal_strlit("existing"); reveal_strlit("platform"); reveal_strlit("unavailable");
        assert("existing"@[0] != "platform"@[0]);
    }
    if equal_text(mode,"unavailable") { Manager::Reject }
    else if equal_text(mode,"existing") && !stage_component_recipe(recipe,hosted) { Manager::Existing }
    else { Manager::Stage }
}

pub fn check_stage(parent:bool,prefix:bool,directory:bool) -> (out:Result<(),&'static str>)
    ensures out.is_ok() == (parent && prefix && directory),
        out.is_err() ==> out->Err_0@ == "mktemp did not return the requested directory"@,
{
    if parent && prefix && directory { Ok(()) } else { Err("mktemp did not return the requested directory") }
}

pub fn cleanup_result<E,F,G>(result:Result<u8,E>, trap:bool, active:u32, mac:bool, report:F, cleanup:G)
    -> (out:Result<u8,E>)
    where F:FnOnce(E), G:FnOnce(u32)->Result<u8,E>,
    requires forall|e:E| report.requires((e,)), forall|line:u32| cleanup.requires((line,)),
    ensures if !trap { out == result } else {
        let line=if mac {active} else {1u32};
        &&& result.is_err() ==> report.ensures((result->Err_0,),())
        &&& (out != Ok(0u8) && cleanup.ensures((line,),out))
            || (cleanup.ensures((line,),Ok::<u8,E>(0u8)) &&
                out == match result { Ok(code)=>Ok(code),Err(_)=>Ok(1u8) })
    },
{
    if !trap { return result; }
    let code = match result { Ok(c)=>c,Err(e)=>{report(e);1u8} };
    let status=cleanup(if mac {active} else {1u32})?;
    if status!=0 { Ok(status) } else { Ok(code) }
}

pub fn bind_manager<E,F,G,H>(download:Result<u8,E>, checksum:F, executable:G, install:H)
    -> (out:Result<u8,E>)
    where F:FnOnce()->Result<u8,E>,G:FnOnce()->Result<u8,E>,H:FnOnce()->Result<u8,E>,
    requires checksum.requires(()),executable.requires(()),install.requires(()),
    ensures if download != Ok(0u8) { out == download }
        else {
            (out != Ok(0u8) && checksum.ensures((),out)) ||
            (checksum.ensures((),Ok::<u8,E>(0u8)) && (
                (out != Ok(0u8) && executable.ensures((),out)) ||
                (executable.ensures((),Ok::<u8,E>(0u8)) && install.ensures((),out))
            ))
        },
{
    let status=download?;
    if status!=0 {return Ok(status);}
    let status=checksum()?;
    if status!=0 {return Ok(status);}
    on_success(executable(),install)
}



#[derive(Copy,Clone)]
pub enum Token { Prefix, Name, Variable }

pub open spec fn allowed(byte:u8, mode:Token) -> bool {
    let upper = 65 <= byte <= 90;
    let word = upper || 97 <= byte <= 122 || 48 <= byte <= 57 || byte == 45;
    match mode {
        Token::Prefix => word || byte == 95 || byte == 46,
        Token::Name => word,
        Token::Variable => upper || byte == 95,
    }
}

pub open spec fn token(bytes:Seq<u8>,mode:Token) -> bool {
    (bytes.len() > 0 || mode is Variable) &&
        forall|i:int| 0<=i<bytes.len() ==> allowed(bytes[i],mode)
}

pub fn valid_token(bytes:&[u8], mode:Token) -> (ok:bool)
    ensures ok == token(bytes@,mode),
{
    if bytes.len()==0 { return matches!(mode,Token::Variable); }
    let mut i=0;
    while i<bytes.len()
        invariant i<=bytes.len(), bytes.len()>0, forall|j:int| 0<=j<i ==> allowed(bytes@[j],mode),
        decreases bytes.len()-i,
    {
        let b=bytes[i];
        let upper=65<=b && b<=90;
        let word=upper || (97<=b && b<=122) || (48<=b && b<=57) || b==45;
        let ok=match mode { Token::Prefix => word || b==95 || b==46, Token::Name=>word,
            Token::Variable=>upper || b==95 };
        if !ok {
            assert(!allowed(bytes@[i as int],mode));
            return false;
        }
        i+=1;
    }
    true
}

pub fn valid_declaration(name:&[u8],variable:&[u8]) -> (ok:bool)
    ensures ok == (token(name@,Token::Name) && name@[0]!=45 && token(variable@,Token::Variable)),
{
    valid_token(name,Token::Name) && name[0]!=45 && valid_token(variable,Token::Variable)
}

pub fn validate_plan(prefix:&[u8], recipe:Option<bool>, filter:Option<&[String]>)
    -> (out:Result<(),&'static str>)
    ensures if !token(prefix@,Token::Prefix) { out.is_err() && out->Err_0@ == "invalid CI stage prefix"@ }
        else if recipe == Some(false) { out.is_err() && out->Err_0@ == "expected a checkout-relative CI recipe"@ }
        else if filter.is_none() { out == Ok(()) }
        else {
            let names=filter.unwrap();
            &&& out.is_ok() == (recipe.is_some() && names.len()>0 &&
                forall|i:int| 0<=i<names.len() ==> token(vstd::utf8::encode_utf8(names@[i]@),Token::Name))
            &&& out.is_err() ==> out->Err_0@ == "expected a recipe with named CI tool sections"@
        },
{
    if !valid_token(prefix,Token::Prefix) { return Err("invalid CI stage prefix"); }
    if let Some(false)=recipe { return Err("expected a checkout-relative CI recipe"); }
    if let Some(names)=filter {
        if recipe.is_none() || names.len()==0 { return Err("expected a recipe with named CI tool sections"); }
        let mut i=0;
        while i<names.len()
            invariant i<=names.len(), names.len()>0, recipe==Some(true),
                token(prefix@,Token::Prefix), filter==Some(names),
                forall|j:int| 0<=j<i ==> token(vstd::utf8::encode_utf8(names@[j]@),Token::Name),
            decreases names.len()-i,
        {
            if !valid_token(names[i].as_str().as_bytes(),Token::Name) {
                assert(!token(vstd::utf8::encode_utf8(names@[i as int]@),Token::Name));
                return Err("expected a recipe with named CI tool sections");
            }
            i+=1;
        }
    }
    Ok(())
}

pub fn prepare_links<E,F:FnOnce()->Result<u8,E>>(line:Option<u32>,mac:bool,unit:bool,available:bool,
    brew:F) -> (out:Result<u8,E>)
    requires brew.requires(()),
    ensures if line.is_some() && mac && unit && !available { brew.ensures((),out) } else { out == Ok(0u8) },
{
    if needs_coreutils(line.is_some(),mac,unit,available) { brew() } else { Ok(0) }
}



pub fn package_update<E,Q,F>(platform:&[u8],expected:&[u8], query:Q, refresh:F)
    -> (out:Result<u8,E>)
    where Q:FnOnce()->Result<Vec<u8>,E>, F:FnOnce()->Result<u8,E>,
    requires query.requires(()), refresh.requires(()),
    ensures if platform@ != vstd::utf8::encode_utf8("Linux"@) { out == Ok(0u8) }
        else { (out.is_err() && query.ensures((),Err::<Vec<u8>,E>(out->Err_0))) ||
            exists|v:Vec<u8>| #[trigger] query.ensures((),Ok::<Vec<u8>,E>(v)) &&
                if v@ == expected@ { out == Ok(0u8) } else { refresh.ensures((),out) }
        },
{
    if !equal_bytes(platform,"Linux".as_bytes()) { return Ok(0); }
    let installed=query()?;
    if !needs_package(expected,installed.as_slice()) { return Ok(0); }
    refresh()
}

pub fn on_success<E,F:FnOnce()->Result<u8,E>>(first:Result<u8,E>, next:F) -> (out:Result<u8,E>)
    requires next.requires(()),
    ensures if first == Ok(0u8) { next.ensures((),out) } else { out == first },
{
    if let Ok(0) = first { next() } else { first }
}



#[derive(Debug,PartialEq,Eq)]
pub enum EntryStyle { Plain, Mac, Posix }

pub fn entry_style(public:bool, mac:bool) -> (style:EntryStyle)
    ensures (style is Plain) == !public, (style is Mac) == (public && mac),
        (style is Posix) == (public && !mac),
{
    if !public { EntryStyle::Plain } else if mac { EntryStyle::Mac } else { EntryStyle::Posix }
}

pub fn lookup_failure(public:bool, missing:bool, denied:bool, mac:bool, single:bool)
    -> (out:Option<(bool,&'static str,u8)>)
    ensures out.is_some() == (public && (missing || denied)),
        out.is_some() ==> (out.unwrap().0 == (!missing && mac && single)
            && out.unwrap().1@ == (if !missing { "Permission denied"@ }
                else if mac { "command not found"@ } else { "not found"@ })
            && out.unwrap().2 == (if missing || !mac { 127u8 } else { 1u8 })),
{
    if !public || !(missing || denied) { return None; }
    let message = if !missing { "Permission denied" } else if mac { "command not found" } else { "not found" };
    Some((!missing && mac && single,message,missing_command_status(missing,mac)))
}

pub fn parameter<'a>(mac:bool, required:Option<&'a str>) -> (out:(&'a str,u8))
    ensures out.0@ == match required { Some(text)=>text@,
        None => if mac { "unbound variable"@ } else { "parameter not set"@ } },
        out.1 == if mac { 1u8 } else { 2u8 },
{
    let text=match required { Some(s)=>s, None=>if mac { "unbound variable" } else { "parameter not set" } };
    (text, if mac {1} else {2})
}

pub fn executable_probe<F:FnOnce()->bool>(file:bool,access:F) -> (ok:bool)
    requires access.requires(()),
    ensures if file { access.ensures((),ok) } else { !ok },
{ file && access() }

pub fn pipeline<T,A,E>(last:Result<T,E>, worker:Result<A,E>) -> (out:Result<T,E>)
    ensures out == match worker { Ok(_) => last, Err(e) => Err(e) },
{
    worker?;
    last
}



pub fn direct_config<E,F:FnOnce()->Result<(),E>,G:FnOnce()->E>(nested:bool, load:F, invalid:G)
    -> (out:Result<(),E>)
    requires load.requires(()), invalid.requires(()),
    ensures if nested { out.is_err() && invalid.ensures((),out->Err_0) } else { load.ensures((),out) },
{ if nested { Err(invalid()) } else { load() } }

pub fn advertised<'a>(name:&str, branch:Option<&'a str>) -> (out:Option<&'a str>)
    ensures out == if name@ == "HEAD"@ {branch} else {None},
{ if equal_text(name,"HEAD") {branch} else {None} }

pub fn command_text<E,F:FnOnce()->Result<String,E>,G:FnOnce()->E>(ok:bool, decode:F, error:G)
    -> (out:Result<String,E>)
    requires decode.requires(()),error.requires(()),
    ensures if ok { decode.ensures((),out) } else { out.is_err() && error.ensures((),out->Err_0) },
{ if ok { decode() } else { Err(error()) } }



pub open spec fn rendered(lines:Seq<&str>, repo:Seq<char>, branch:Seq<char>)
    -> Option<(bool,bool,Seq<char>)> decreases lines.len()
{
    if lines.len()==0 { Some((false,false,Seq::empty())) } else {
        let line = lines.last()@;
        let bytes = vstd::utf8::encode_utf8(line);
        let r = starts(bytes,vstd::utf8::encode_utf8("repository:"@));
        let b = !r && starts(bytes,vstd::utf8::encode_utf8("dev_branch:"@));
        match rendered(lines.drop_last(),repo,branch) {
            None => None,
            Some((seen_r,seen_b,text)) =>
                if (r && seen_r) || (b && seen_b) { None } else {
                    Some((r || seen_r,b || seen_b,text +
                        (if r { repo } else if b { branch } else { line })
                        + if r || b { ending(bytes) } else { ""@ }))
                }
        }
    }
}

proof fn duplicate_persists(lines:Seq<&str>,n:int,r:Seq<char>,b:Seq<char>)
    requires 0<=n<=lines.len(),rendered(lines.take(n),r,b).is_none(),
    ensures rendered(lines,r,b).is_none(),
    decreases lines.len()-n,
{
    if n<lines.len() {
        assert(lines.drop_last().take(n) =~= lines.take(n));
        duplicate_persists(lines.drop_last(),n,r,b);
    } else { assert(lines.take(n) =~= lines); }
}

pub fn answers(lines:&[&str],repo:&str,branch:&str) -> (out:Option<String>)
    ensures match rendered(lines@,repo@,branch@) {
        Some((true,true,text)) => out.is_some() && out.unwrap()@ == text,
        _ => out.is_none(),
    },
{
    let mut fields = AnswerFields{repository:false,branch:false};
    let mut result = String::new();
    let mut i=0;
    assert(lines@.take(0) =~= Seq::<&str>::empty());
    while i < lines.len()
        invariant i <= lines.len(),
            rendered(lines@.take(i as int),repo@,branch@) == Some((fields.repository,fields.branch,result@)),
        decreases lines.len()-i,
    {
        let ghost next = lines@.take(i as int + 1);
        assert(next.last() == lines@[i as int]);
        assert(next.drop_last() =~= lines@.take(i as int));
        reveal_with_fuel(rendered,2);
        let pair=fields.line(lines[i],repo,branch);
        if let Some((piece,end))=pair {
            result.push_str(piece);
            result.push_str(end);
        } else {
            assert(rendered(next,repo@,branch@).is_none());
            proof { duplicate_persists(lines@,i as int+1,repo@,branch@); }
            return None;
        }
        i+=1;
    }
    assert(lines@.take(lines.len() as int) =~= lines@);
    if fields.complete() { Some(result) } else { None }
}



pub fn registry_path<'a>(object:bool, registry:Option<bool>, workflow:Option<Option<&'a str>>)
    -> (out:Result<Option<&'a str>, &'static str>)
    ensures if !object { out.is_err() && out->Err_0@ == "host configuration must be an object"@ }
        else if registry == Some(false) { out.is_err() && out->Err_0@ == "invalid registries object"@ }
        else if registry.is_none() || workflow.is_none() { out == Ok(None) }
        else if workflow == Some(None) { out.is_err() && out->Err_0@ == "invalid workflow registry path"@ }
        else { out == Ok(workflow.unwrap()) },
{
    if !object { return Err("host configuration must be an object"); }
    match registry {
        None => Ok(None),
        Some(false) => Err("invalid registries object"),
        Some(true) => match workflow {
            None => Ok(None), Some(None) => Err("invalid workflow registry path"), Some(path) => Ok(path),
        }
    }
}

#[derive(PartialEq,Eq,Debug)]
pub enum ConfigKind { Direct, Platforms, Missing, Unsupported }

pub fn selector(schema:&str, count:usize) -> (out:ConfigKind)
    ensures
        (out is Direct) == !starts(vstd::utf8::encode_utf8(schema@),vstd::utf8::encode_utf8("chrono-git-configs/"@)),
        out !is Direct ==> ((out is Missing) == (count==0)),
        out !is Direct && count>0 ==> ((out is Platforms) == (schema@ == "chrono-git-configs/v1"@)),
{
    if !byte_prefix(schema.as_bytes(),"chrono-git-configs/".as_bytes()) { ConfigKind::Direct }
    else if count==0 { ConfigKind::Missing }
    else if equal_text(schema,"chrono-git-configs/v1") { ConfigKind::Platforms }
    else { ConfigKind::Unsupported }
}

pub fn merge_target<E,F:FnOnce(&String,&String)->E>(previous:Option<String>, branch:String, blank:bool, missing:E, conflict:F)
    -> (out:Result<Option<String>,E>)
    requires forall|p:&String,q:&String| conflict.requires((p,q)),
    ensures if blank { out == Err(missing) }
        else if previous.is_some() && previous.unwrap()@ != branch@ {
            out.is_err() && conflict.ensures((&previous.unwrap(),&branch),out->Err_0)
        } else { out == Ok(Some(branch)) },
{
    if blank { return Err(missing); }
    if let Some(old_target) = previous {
        if !equal_text(old_target.as_str(),branch.as_str()) {
            return Err(conflict(&old_target,&branch));
        }
    }
    Ok(Some(branch))
}

pub fn migrate(same_repo:bool, old_branch:&str, branch:&str) -> (change:bool)
    ensures change == (!same_repo && old_branch@ != branch@),
{ !same_repo && !equal_text(old_branch,branch) }

pub fn workflow_edit<T,E,F:FnOnce()->Result<T,E>>(target:&str, inherited:&str, edit:F)
    -> (out:Result<Option<T>,E>)
    requires edit.requires(()),
    ensures if target@ != inherited@ { out == Ok(None) }
        else { match out { Ok(Some(value)) => edit.ensures((),Ok::<T,E>(value)),
            Err(e) => edit.ensures((),Err::<T,E>(e)), _ => false } },
{ selected(equal_text(target,inherited),edit) }

pub fn separate_output(pr:bool, answers:bool) -> (ok:bool)
    ensures ok == (!pr && !answers),
{ !pr && !answers }

pub fn checked_repo(valid:bool, unique:bool, error:String) -> (out:Result<(),String>)
    ensures out == if valid && unique { Ok(()) } else { Err(error) },
{ if valid && unique { Ok(()) } else { Err(error) } }

pub fn include_check<E,F:FnOnce()->E>(empty:bool, matched:bool, present:bool, invalid:F)
    -> (out:Result<bool,E>)
    requires invalid.requires(()),
    ensures if empty { out.is_err() && invalid.ensures((),out->Err_0) } else { out == Ok(matched && !present) },
{
    if empty { return Err(invalid()); }
    Ok(matched && !present)
}



pub fn event_default(matched:bool, branch:Option<&str>) -> (out:Option<String>)
    ensures out.is_some() == (matched && branch.is_some() && branch.unwrap()@.len() > 0),
        out.is_some() ==> out.unwrap()@ == branch.unwrap()@,
{
    if matched {
        if let Some(value) = branch {
            if !value.is_empty() { return Some(value.to_string()); }
        }
    }
    None
}

pub fn origin_target<E,F,G>(valid:bool, source:bool, event:F, remote:G, invalid:E)
    -> (out:Result<Option<String>,E>)
    where F:FnOnce()->Result<Option<String>,E>, G:FnOnce()->Result<String,E>,
    requires event.requires(()), remote.requires(()),
    ensures if !valid { out == Err(invalid) }
        else if source { out == Ok(None) }
        else { out != Ok(None) && (
            event.ensures((),out)
            || (event.ensures((),Ok::<Option<String>,E>(None)) && match out {
                Ok(Some(value)) => remote.ensures((),Ok::<String,E>(value)),
                Err(e) => remote.ensures((),Err::<String,E>(e)),
                _ => false,
            })
        ) },
{
    if !valid { return Err(invalid); }
    if source { return Ok(None); }
    match event()? {
        Some(branch) => Ok(Some(branch)),
        None => Ok(Some(remote()?)),
    }
}

pub fn source_branch<E,F:FnOnce()->Result<String,E>>(origin:Option<String>, local:F)
    -> (out:Result<String,E>)
    requires local.requires(()),
    ensures match origin { Some(branch) => out == Ok(branch), None => local.ensures((),out) },
{
    match origin { Some(branch) => Ok(branch), None => local() }
}

pub fn optional_file<E>(read:Result<Vec<u8>,(bool,E)>) -> (out:Result<Option<Vec<u8>>,E>)
    ensures out == match read { Ok(bytes) => Ok(Some(bytes)), Err((true,_)) => Ok(None), Err((false,e)) => Err(e) },
{
    match read { Ok(bytes) => Ok(Some(bytes)), Err((true,_)) => Ok(None), Err((false,e)) => Err(e) }
}

pub fn selected<T,E,F:FnOnce()->Result<T,E>>(enabled:bool, load:F) -> (out:Result<Option<T>,E>)
    requires load.requires(()),
    ensures if enabled { match out {
        Ok(Some(value)) => load.ensures((),Ok::<T,E>(value)),
        Err(e) => load.ensures((),Err::<T,E>(e)),
        _ => false,
    } } else { out == Ok(None) },
{
    if enabled { Ok(Some(load()?)) } else { Ok(None) }
}

pub fn setup_changes<T,E,P,S>(ci:bool, instructions:bool, plan:P, sync:S, pr:T, answers:T)
    -> (out:Result<Vec<T>,E>)
    where P:FnOnce()->Result<Vec<T>,E>, S:FnOnce()->Result<(),E>,
    requires plan.requires(()), sync.requires(()),
    ensures if ci { out.is_ok() && out->Ok_0@ == seq![pr] }
        else { (out.is_err() && plan.ensures((),out))
            || exists|workflows:Vec<T>| #[trigger] plan.ensures((),Ok::<Vec<T>,E>(workflows)) && (
                (instructions && out.is_err() && sync.ensures((),Err::<(),E>(out->Err_0)))
                || ((!instructions || sync.ensures((),Ok::<(),E>(()))) && out.is_ok()
                    && out->Ok_0@ == workflows@ + seq![pr,answers])
            )
        },
{
    let (update,sync_rules) = source_updates(ci,instructions);
    if !update { return Ok(vec![pr]); }
    let mut changes = plan()?;
    if sync_rules { sync()?; }
    let ghost before = changes@;
    changes.push(pr);
    changes.push(answers);
    assert(changes@ =~= before + seq![pr,answers]);
    Ok(changes)
}



pub fn change_bytes<'a,E,W,D>(before:Option<&[u8]>, after:Option<&'a [u8]>, write:W, remove:D)
    -> (out:Result<(),E>)
    where W:FnOnce(&'a [u8])->Result<(),E>, D:FnOnce()->Result<(),E>,
    requires remove.requires(()), forall|b:&'a [u8]| write.requires((b,)),
    ensures match (before,after) {
        (None,None) => out == Ok(()),
        (Some(_),None) => remove.ensures((),out),
        (_,Some(bytes)) => if before.is_some() && before.unwrap()@ == bytes@ { out == Ok(()) }
                            else { write.ensures((bytes,),out) },
    },
{
    match after {
        None => if before.is_some() { remove() } else { Ok(()) },
        Some(bytes) => {
            if let Some(previous) = before {
                if equal_bytes(previous,bytes) { return Ok(()); }
            }
            write(bytes)
        },
    }
}

#[verifier::prophetic]
pub open spec fn restored<R:Fn(usize)->Result<(),String>>(undo:R,i:usize) -> bool {
    exists|r:Result<(),String>| #[trigger] undo.ensures((i,),r)
}

/// On failure, visit the committed prefix in reverse, including after a restore error.
fn restore<R:Fn(usize)->Result<(),String>>(count:usize, original:String, undo:R) -> (out:String)
    requires forall|i:usize| i < count ==> undo.requires((i,)),
    ensures out@.take(original@.len() as int) == original@, original@.len() <= out@.len(),
        forall|i:usize| i < count ==> restored(undo,i),
{
    let ghost initial = original@;
    let mut message = original;
    let mut i = count;
    while i > 0
        invariant i <= count,
            forall|j:usize| j < count ==> undo.requires((j,)),
            forall|j:usize| i <= j < count ==> restored(undo,j),
            message@.len() >= initial.len(),
            message@.take(initial.len() as int) == initial,
        decreases i,
    {
        i -= 1;
        let result = undo(i);
        assert(restored(undo,i));
        if let Err(note) = result {
            message.push_str(note.as_str());
            assert(message@.take(initial.len() as int) =~= initial);
        }
    }
    message
}

#[verifier::prophetic]
pub open spec fn applied<W:Fn(usize)->Result<(),String>>(write:W,i:usize) -> bool {
    exists|r:Result<(),String>| #[trigger] write.ensures((i,),r) && r.is_ok()
}

pub fn transaction<W,R>(count:usize, apply:W, undo:R) -> (out:Result<(),String>)
    where W:Fn(usize)->Result<(),String>, R:Fn(usize)->Result<(),String>,
    requires forall|i:usize| i < count ==> apply.requires((i,)),
        forall|i:usize| i < count ==> undo.requires((i,)),
    ensures
        out.is_ok() ==> forall|i:usize| i < count ==> applied(apply,i),
        out.is_err() ==> exists|i:usize,e:String| i < count &&
            #[trigger] apply.ensures((i,),Err::<(),String>(e)) &&
            (forall|j:usize| j < i ==> applied(apply,j)) &&
            (forall|j:usize| j < i ==> restored(undo,j)) &&
            e@.len() <= out->Err_0@.len() && out->Err_0@.take(e@.len() as int) == e@,
{
    let mut i = 0;
    while i < count
        invariant i <= count,
            forall|j:usize| j < count ==> apply.requires((j,)),
            forall|j:usize| j < count ==> undo.requires((j,)),
            forall|j:usize| j < i ==> applied(apply,j),
        decreases count - i,
    {
        let result = apply(i);
        assert(apply.ensures((i,),result));
        match result {
            Err(error) => return Err(restore(i,error,undo)),
            Ok(()) => { assert(result.is_ok()); assert(applied(apply,i)); }
        }
        i += 1;
    }
    Ok(())
}


pub fn stage_component_recipe(has_recipe: bool, hosted: bool) -> (stage: bool)
    ensures stage == (has_recipe && hosted),
{ has_recipe && hosted }

pub fn use_component_arguments(enabled: bool, count: usize) -> (selected: bool)
    ensures selected == (enabled && count > 0),
{ enabled && count > 0 }

pub fn fixed_output_status(mac: bool, cleanup_trap: bool, failure: u8) -> (status: u8)
    ensures status == if mac && cleanup_trap { 0u8 } else { failure },
{
    if mac && cleanup_trap { 0 } else { failure }
}

pub fn ci_recipe_substitution(replace_existing_query: bool) -> (prefix: &'static str)
    ensures prefix@ == if replace_existing_query {
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#@
    } else {
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#@
    },
{
    if replace_existing_query {
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#
    } else {
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#
    }
}

pub fn use_component_output(hosted: bool, mapped: bool) -> (used: bool)
    ensures used == (hosted && mapped),
{ hosted && mapped }

pub fn component_recipe_prefix(plain_urls: bool, replace_query: bool) -> (prefix: &'static str)
    ensures prefix@ == if plain_urls {
        r#"s|url = "\(https://github\.com/[^"?#]*\)"|url = "\1?request="#@
    } else if replace_query {
        r#"s|url = "\(https://github\.com/[^?" ]*\)\(\?[^"]*\)\{0,1\}"|url = "\1?request="#@
    } else {
        r#"s|url = "\(https://github\.com/[^"]*\)"|url = "\1?request="#@
    },
{
    if plain_urls {
        r#"s|url = "\(https://github\.com/[^"?#]*\)"|url = "\1?request="#
    } else {
        ci_recipe_substitution(replace_query)
    }
}

pub fn needs_coreutils(enabled: bool, mac: bool, unit_ci: bool, available: bool) -> (needed: bool)
    ensures needed == (enabled && mac && unit_ci && !available),
{ enabled && mac && unit_ci && !available }

/// The hosted shells attribute a missing multiline command to different lines.
pub fn filter_error_line(mac: bool, start: u32, end: u32) -> (line: u32)
    ensures line == if mac { end } else { start },
{ if mac { end } else { start } }

/// The hosted shell requires a literal prefix and suffix separated by a wildcard.
/// Wildcard matching in a shell case also admits slashes and an empty middle.
pub fn component_path(path: &[u8], prefix: &[u8], suffix: &[u8]) -> (ok: bool)
    ensures ok == (prefix@.len() + suffix@.len() <= path@.len()
        && path@.take(prefix@.len() as int) == prefix@
        && path@.skip(path@.len() as int - suffix@.len() as int) == suffix@),
{
    if prefix.len() > path.len() || suffix.len() > path.len() - prefix.len() {
        return false;
    }
    let start = path.len() - suffix.len();
    let head = byte_prefix(path, prefix);
    let tail = byte_prefix(&path[start..], suffix);
    proof {
        assert(head == (path@.take(prefix@.len() as int) =~= prefix@));
        assert(tail == (path@.skip(start as int) =~= suffix@));
    }
    head && tail
}

/// Shell command substitution removes every trailing line feed and preserves other bytes.
pub fn command_path_end(bytes: &[u8]) -> (end: usize)
    ensures end <= bytes.len(),
        end > 0 ==> bytes@[end - 1] != 10,
        forall|i: int| end <= i < bytes.len() ==> bytes@[i] == 10,
{
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1] == 10
        invariant end <= bytes.len(), forall|i: int| end <= i < bytes.len() ==> bytes@[i] == 10,
        decreases end,
    {
        end -= 1;
    }
    end
}

/// Preserve the platform shell status for failed command lookup.
pub fn missing_command_status(missing: bool, macos: bool) -> (code: u8)
    ensures code == if missing || !macos {127u8} else {1u8},
{
    if missing || !macos {127} else {1}
}

/// Select the tracked outputs this invocation may update.
pub fn source_updates(ci: bool, instructions: bool) -> (writes: (bool, bool))
    ensures writes.0 == !ci, writes.1 == (!ci && instructions),
{
    (!ci, !ci && instructions)
}

/// The empty development-branch answer renders the Copier default target, main.
pub fn inherited_target<'a>(answer: &'a str) -> (target: &'a str)
    ensures target@ == (if answer@.len() == 0 { "main"@ } else { answer@ }),
{
    if answer.is_empty() { "main" } else { answer }
}

pub struct AnswerFields {
    pub repository: bool,
    pub branch: bool,
}

pub open spec fn starts(bytes: Seq<u8>, key: Seq<u8>) -> bool {
    key.len() <= bytes.len() && forall|i: int| 0 <= i < key.len() ==> bytes[i] == key[i]
}

pub open spec fn ending(bytes: Seq<u8>) -> Seq<char> {
    if bytes.len() == 0 || bytes.last() != 10 { ""@ }
    else if bytes.len() >= 2 && bytes[bytes.len() - 2] == 13 { "\r\n"@ }
    else { "\n"@ }
}

fn line_ending(bytes: &[u8]) -> (suffix: &'static str)
    ensures suffix@ == ending(bytes@),
{
    let n = bytes.len();
    if n == 0 || bytes[n - 1] != 10 { "" }
    else if n >= 2 && bytes[n - 2] == 13 { "\r\n" }
    else { "\n" }
}

impl AnswerFields {
    pub fn complete(&self) -> (ok: bool)
        ensures ok == (self.repository && self.branch),
    { self.repository && self.branch }

    /// Return the two fragments emitted for this physical line, or reject a repeated key.
    pub fn line<'a>(&mut self, line: &'a str, repository: &'a str, branch: &'a str)
        -> (fragments: Option<(&'a str, &'a str)>)
        ensures ({
            let bytes = vstd::utf8::encode_utf8(line@);
            let repo = starts(bytes, vstd::utf8::encode_utf8("repository:"@));
            let dev = !repo && starts(bytes, vstd::utf8::encode_utf8("dev_branch:"@));
            let duplicate = (repo && old(self).repository) || (dev && old(self).branch);
            &&& fragments.is_none() == duplicate
            &&& final(self).repository == (old(self).repository || repo)
            &&& final(self).branch == (old(self).branch || dev)
            &&& match fragments {
                Some((text, suffix)) =>
                    text@ == (if repo { repository@ } else if dev { branch@ } else { line@ })
                    && suffix@ == (if repo || dev { ending(bytes) } else { ""@ }),
                None => true,
            }
        }),
    {
        let bytes = line.as_bytes();
        if byte_prefix(bytes, "repository:".as_bytes()) {
            if self.repository { return None; }
            self.repository = true;
            Some((repository, line_ending(bytes)))
        } else if byte_prefix(bytes, "dev_branch:".as_bytes()) {
            if self.branch { return None; }
            self.branch = true;
            Some((branch, line_ending(bytes)))
        } else { Some((line, "")) }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Value};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4728016901e1c6deda2dad5be4c7d58dd3a1d1bcf016aae22ca9d51c92510625 Split native URL and SCP fields for origin_parts, github_repository and admitted_origin.
fn repository(url: &str) -> Result<&str, String> {
    let invalid = || "origin must identify a GitHub owner/repository".to_owned();
    let scheme = url.split_once("://").map(|(_, rest)| {
        rest.split_once('/').map(|(authority, path)| {
            let host = authority.rsplit('@').next().unwrap_or(authority);
            (host.split(':').next().unwrap_or(host), path)
        })
    });
    let scp = url
        .split_once(':')
        .map(|(authority, path)| (authority.rsplit('@').next().unwrap_or(authority), path));
    let (authority, path) = origin_parts(scheme, scp).ok_or_else(invalid)?;
    let path = path.trim_end_matches('/');
    let path = path.strip_suffix(".git").unwrap_or(path);
    let (owner, name) = path.split_once('/').ok_or_else(invalid)?;
    admitted_origin(
        crate::verified_bindings::github_repository(
            authority.as_bytes(),
            owner.as_bytes(),
            name.as_bytes(),
        ),
        path,
        invalid,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 742ddab0b0ab9e95ae333ecf644330ba9dd8f5180448aafddf530f8c9ce4398f Decode the GitHub event and supply the ASCII repository identity and optional branch to event_default.
fn event_branch(path: &Path, repo: &str) -> Result<Option<String>, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let event: Value = serde_json::from_slice(&bytes).map_err(|e| format!("GitHub event: {e}"))?;
    let identity = &event["repository"];
    Ok(event_default(
        identity["full_name"]
            .as_str()
            .is_some_and(|s| s.eq_ignore_ascii_case(repo)),
        identity["default_branch"].as_str(),
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 518192d6adce49f002cc81c20d2b03bd3f14ced9d08eabf8f4825ec8e943e06e Serialize each answer as JSON and pass physical lines with delimiters to answers.
fn update_answers(text: &str, repo: &str, branch: &str) -> Result<String, String> {
    let repository = format!(
        "repository: {}",
        serde_json::to_string(repo).map_err(|e| e.to_string())?
    );
    let branch = format!(
        "dev_branch: {}",
        serde_json::to_string(branch).map_err(|e| e.to_string())?
    );
    let invalid = "expected exactly one repository and dev_branch in template-answers.yml";
    let lines = text.split_inclusive('\n').collect::<Vec<_>>();
    answers(&lines, &repository, &branch).ok_or_else(|| invalid.to_owned())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 209d5895c3232d3abdcc69a1a7c55efdd0d21779491a4e154debef515906875f Decode JSON and supply set and membership observations to checked_repo and bind_check.
fn bind_repository_checks(settings: &mut Map<String, Value>, repo: &str) -> Result<(), String> {
    when_present(
        settings.remove("additional_required_checks_by_repository"),
        |scoped| {
            let scoped: std::collections::BTreeMap<String, Vec<String>> =
                serde_json::from_value(scoped).map_err(|e| format!("pr-policy.json: {e}"))?;
            let base = settings
                .get_mut("required_checks")
                .and_then(Value::as_array_mut)
                .ok_or("pr-policy.json: expected a required_checks array")?;
            let mut repositories = std::collections::BTreeSet::new();
            for (name, checks) in scoped {
                let valid = name.split_once('/').is_some_and(|(owner, project)| {
                    crate::verified_bindings::github_repository(
                        b"github.com",
                        owner.as_bytes(),
                        project.as_bytes(),
                    )
                });
                checked_repo(
                    valid,
                    repositories.insert(name.to_ascii_lowercase()),
                    format!("pr-policy.json: invalid or duplicate repository {name}"),
                )?;
                let matched = name.eq_ignore_ascii_case(repo);
                for check in checks {
                    let present = matched && base.iter().any(|existing| existing == &check);
                    let empty = check.trim().is_empty();
                    bind_check(
                        check,
                        empty,
                        matched,
                        present,
                        || format!("pr-policy.json: empty check for {name}"),
                        |check| base.push(Value::String(check)),
                    )?;
                }
            }
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7facd7d8822bbd6b077e41d9540677c8647143619d0802de103ddf4face7dd0d Supply the OS NotFound observation and original bytes to optional_file.
fn read_optional(path: &Path) -> Result<Option<Vec<u8>>, String> {
    optional_file(fs::read(path).map_err(|e| {
        (
            e.kind() == io::ErrorKind::NotFound,
            format!("{}: {e}", path.display()),
        )
    }))
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct TemplateIdentity {
    repository: String,
    dev_branch: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e40ff4c12875a4eb5d54bcef00da085b5ecd4e207dd245b9ef3fecd42b74d24f Supply JSON field kinds to registry_path and insert the selected workflow via when_present.
fn add_workflow(
    policy: &Value,
    paths: &mut std::collections::BTreeSet<String>,
) -> Result<(), String> {
    let registry = policy.get("registries");
    let workflow = registry.and_then(|v| v.get("workflow"));
    when_present(
        registry_path(
            policy.is_object(),
            registry.map(Value::is_object),
            workflow.map(Value::as_str),
        )?,
        |path| {
            paths.insert(path.to_owned());
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a2900744db0f5bf0dce11295d18e72b46b6085f4e9fdd8130c718d9400b5d20e Decode native configuration files and iterate platform entries through load_policies and direct_config.
fn registered_workflows(root: &Path) -> Result<std::collections::BTreeSet<String>, String> {
    use std::collections::BTreeSet;
    let mut workflows = BTreeSet::new();
    let entry = crate::files::checked_path(root, ".chrono-harness/config.json")?;
    when_present(read_optional(&entry)?, |bytes| {
        let config = crate::codec::json(&bytes).map_err(|e| format!("{}: {e}", entry.display()))?;
        let schema = config["schema"].as_str().unwrap_or_default();
        let platforms = config["platforms"].as_object();

        load_policies(
            selector(schema, platforms.map_or(0, Map::len)),
            &mut workflows,
            |paths| add_workflow(&config, paths),
            |paths| {
                let configs = platforms
                    .ok_or("missing platform configurations")?
                    .values()
                    .map(|p| p.as_str().ok_or("missing platform policy path"))
                    .collect::<Result<BTreeSet<_>, _>>()?;
                for registered in configs {
                    let path = crate::files::checked_path(root, registered)?;
                    let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                    let policy =
                        crate::codec::json(&bytes).map_err(|e| format!("{registered}: {e}"))?;
                    direct_config(
                        policy.get("platforms").is_some(),
                        || add_workflow(&policy, paths).map_err(|e| format!("{registered}: {e}")),
                        || format!("{registered}: expected a direct host configuration"),
                    )?;
                }
                Ok(())
            },
            || format!("unsupported Git config selector {schema}, use chrono-git-configs/v1"),
        )
    })?;
    Ok(workflows)
}

#[cfg(not(verus_keep_ghost))]
struct FileChange {
    path: PathBuf,
    previous: Option<Vec<u8>>,
    next: Option<Vec<u8>>,
    mode: u32,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d73ce5b88a1af6c88e49ce99b0e586586ff662c7ca6bd02cc94e6f9012537dd4 Deserialize the borrowed top-level JSON token and its branch text.
fn workflow_target<'a>(registered: &str, bytes: &'a [u8]) -> Result<(&'a str, String), String> {
    #[derive(serde::Deserialize)]
    struct Workflow<'a> {
        #[serde(borrow)]
        target_branch: &'a serde_json::value::RawValue,
    }
    let workflow: Workflow =
        serde_json::from_slice(bytes).map_err(|e| format!("{registered}: {e}"))?;
    let raw = workflow.target_branch.get();
    let branch =
        serde_json::from_str(raw).map_err(|e| format!("{registered}: target_branch: {e}"))?;
    Ok((raw, branch))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6e5d396ea69e04bcf8a4db0df66dc90c9e3c224055fb8dae0ea03ebf89e6c79 Read workflow tokens and diagnose conflicting and absent targets through merge_target and require_target.
fn source_target(root: &Path) -> Result<String, String> {
    let mut target = None;
    for registered in registered_workflows(root)? {
        let path = crate::files::checked_path(root, &registered)?;
        let bytes = fs::read(path).map_err(|e| format!("{registered}: {e}"))?;
        let (_, branch) = workflow_target(&registered, &bytes)?;
        let blank = branch.trim().is_empty();
        target = merge_target(
            target,
            branch,
            blank,
            format!("{registered}: missing template target branch"),
            |previous, branch| {
                format!("{registered}: template target {branch:?} differs from {previous:?}")
            },
        )?;
    }
    require_target(target)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5539099272a5fe675a4dca3f7dd79291c0e9b010ea0a0e5d32736ebaaf5f1ab1 Compare native paths, decode the borrowed target and apply selected edits through check_output and workflow_edit.
fn workflow_changes(
    root: &Path,
    answers: &str,
    repo: &str,
    branch: &str,
) -> Result<Vec<FileChange>, String> {
    use std::os::unix::fs::PermissionsExt;
    let source: TemplateIdentity =
        serde_yaml_ng::from_str(answers).map_err(|e| format!("template-answers.yml: {e}"))?;
    let old_branch = inherited_target(&source.dev_branch);
    let mut changes = Vec::new();
    let paths = selected(
        migrate(
            source.repository.eq_ignore_ascii_case(repo),
            old_branch,
            branch,
        ),
        || registered_workflows(root),
    )?;
    for registered in paths.into_iter().flatten() {
        let path = crate::files::checked_path(root, &registered)?;
        check_output(
            path == root.join(".chrono-harness/pr.json"),
            path == root.join(".chrono-harness/template-answers.yml"),
            || format!("{registered}: workflow registry overlaps another setup output"),
        )?;
        let bytes = fs::read(&path).map_err(|e| format!("{registered}: {e}"))?;
        let (raw, target) = workflow_target(&registered, &bytes)?;
        // RawValue borrows this exact top-level token from the input.
        let start = raw.as_ptr().addr() - bytes.as_ptr().addr();
        let token = start..start + raw.len();
        when_present(
            workflow_edit(&target, old_branch, || -> Result<FileChange, String> {
                let mut next = bytes.clone();
                next.splice(
                    token,
                    serde_json::to_vec(branch).map_err(|e| e.to_string())?,
                );
                let mode = fs::metadata(&path)
                    .map_err(|e| format!("{registered}: {e}"))?
                    .permissions()
                    .mode();
                Ok(FileChange {
                    path,
                    previous: Some(bytes),
                    next: Some(next),
                    mode,
                })
            })?,
            |change| {
                changes.push(change);
                Ok::<_, String>(())
            },
        )?;
    }
    Ok(changes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d8ccebfddb7df958e8e9021b9e702b60220dfb5e4b7ecaacb82894a9db53f63a Bind indices to native paths and forward or reversed file contents for transaction.
fn apply_changes(changes: &[FileChange]) -> Result<(), String> {
    transaction(
        changes.len(),
        |i| {
            let change = &changes[i];
            write_changed(
                &change.path,
                change.previous.as_deref(),
                change.next.as_deref(),
                change.mode,
            )
        },
        |i| {
            let done = &changes[i];
            write_changed(
                &done.path,
                done.next.as_deref(),
                done.previous.as_deref(),
                done.mode,
            )
            .map_err(|rollback| format!("; restoring {}: {rollback}", done.path.display()))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3959275aa9eaa6cec89f7d76960d1e0e619428c19571722fc833fe24a78f9dfb Supply atomic file replacement and removal primitives to change_bytes.
fn write_changed(
    path: &Path,
    previous: Option<&[u8]>,
    next: Option<&[u8]>,
    mode: u32,
) -> Result<(), String> {
    change_bytes(
        previous,
        next,
        |bytes| crate::shared::replace(path, bytes, mode),
        || fs::remove_file(path).map_err(|e| format!("{}: {e}", path.display())),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5d13404c6e6c6a0d5b15f73ec134027e927e806da520b736b08acf15bc0d294f Bind local filesystem and command arguments to prepare_host.
pub fn prepare(
    root: &Path,
    event: Option<&Path>,
    run: impl FnMut(&str, &[&str]) -> Result<String, String>,
) -> Result<String, String> {
    prepare_host(root, event, false, None, run)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 12e860574a67761d6b76c0d0d11026863cced9d348d762466036ce28fe1dba98 Read Git and mise outputs, lock host files and hand setup_changes to publish_setup.
pub fn prepare_host(
    root: &Path,
    event: Option<&Path>,
    ci: bool,
    template_repository: Option<&str>,
    mut run: impl FnMut(&str, &[&str]) -> Result<String, String>,
) -> Result<String, String> {
    let origin = run("git", &["config", "--get", "remote.origin.url"])?;
    let repo = repository(origin.trim())?;
    let valid = template_repository.is_none_or(|name| {
        name.split_once('/').is_some_and(|(owner, project)| {
            crate::verified_bindings::github_repository(
                b"github.com",
                owner.as_bytes(),
                project.as_bytes(),
            )
        })
    });
    let origin_branch = origin_target(
        valid,
        template_repository.is_some_and(|source| source.eq_ignore_ascii_case(repo)),
        || {
            event
                .map(|path| event_branch(path, repo))
                .transpose()
                .map(Option::flatten)
        },
        || {
            run("git", &["ls-remote", "--symref", "origin", "HEAD"])?
                .lines()
                .filter_map(|line| line.split_once('\t'))
                .find_map(|(target, name)| {
                    advertised(name, target.strip_prefix("ref: refs/heads/"))
                })
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| "origin does not advertise its default branch".to_owned())
        },
        "expected --template-repository OWNER/REPO".to_owned(),
    )?;
    let tools: Map<String, Value> =
        serde_json::from_str(&run("mise", &["ls", "--current", "--json"])?)
            .map_err(|e| format!("mise selection: {e}"))?;
    let policy = root.join(".chrono-harness");
    // Serialize setup snapshots and replacements without leaving a lock file in the host.
    let directory = fs::File::open(&policy).map_err(|e| format!("{}: {e}", policy.display()))?;
    directory
        .lock()
        .map_err(|e| format!("{}: {e}", policy.display()))?;
    let branch = source_branch(origin_branch, || source_target(root))?;
    let answers = policy.join("template-answers.yml");
    let old_answers =
        fs::read_to_string(&answers).map_err(|e| format!("{}: {e}", answers.display()))?;
    let new_answers = update_answers(&old_answers, repo, &branch)?;
    let pr = policy.join("pr.json");
    let old_pr = read_optional(&pr)?;
    let new_pr = selected(
        tools.contains_key("http:chrono-pr"),
        || -> Result<_, String> {
            let bytes = fs::read(policy.join("pr-policy.json"))
                .map_err(|e| format!("pr-policy.json: {e}"))?;
            let mut settings: Map<String, Value> =
                serde_json::from_slice(&bytes).map_err(|e| format!("pr-policy.json: {e}"))?;
            bind_repository_checks(&mut settings, repo)?;
            settings.insert("repository".into(), repo.into());
            settings.insert("base".into(), branch.as_str().into());
            let mut output = serde_json::to_vec_pretty(&settings).map_err(|e| e.to_string())?;
            output.push(b'\n');
            Ok(output)
        },
    )?;
    let pr_change = FileChange {
        path: pr,
        previous: old_pr,
        next: new_pr,
        mode: 0o600,
    };
    let workflows = || workflow_changes(root, &old_answers, repo, &branch);
    let sync = || {
        run(
            "mise",
            &[
                "exec",
                "--",
                "chrono-instructions",
                "sync-rules",
                "--host-root",
                ".",
            ],
        )
        .map(|_| ())
    };
    let changes = setup_changes(
        ci,
        tools.contains_key("http:chrono-instructions"),
        workflows,
        sync,
        pr_change,
        FileChange {
            path: answers,
            previous: Some(old_answers.as_bytes().to_vec()),
            next: Some(new_answers.into_bytes()),
            mode: 0o600,
        },
    );
    publish_setup(changes, |changes| apply_changes(&changes))?;
    Ok(format!("Configured {repo} on {branch}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8f319da76d96a26156709bf41d6d2fd36330c27d2865e36da33a83d91e55d164 Read CI variables for event_path and launch native commands for command_text.
pub fn run(template_repository: Option<&str>) -> Result<String, String> {
    let ci = std::env::var("GITHUB_ACTIONS").as_deref() == Ok("true");
    let event = event_path(ci, || std::env::var_os("GITHUB_EVENT_PATH"));
    prepare_host(
        Path::new("."),
        event.as_deref().map(Path::new),
        ci,
        template_repository,
        |program, args| {
            let output = Command::new(program)
                .args(args)
                .stderr(Stdio::inherit())
                .output()
                .map_err(|e| format!("{program}: {e}"))?;
            command_text(
                output.status.success(),
                || String::from_utf8(output.stdout).map_err(|e| format!("{program}: {e}")),
                || format!("{program} {} exited {}", args.join(" "), output.status),
            )
        },
    )
}

/// Produce the finite POSIX dispatch table for a fresh checkout. The selector only
/// matches an observed key. Unknown keys fail before a download or link update.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fad477e70c930339b77891925bcf65ae8f56f581549255b20408a87ced1de042 Render POSIX manager, platform and optional storage_link_rows cases.
pub fn ci_install_table(check_storage_and_links: bool) -> String {
    use crate::verified_bindings::{
        ci_link, ci_manager, ci_mise_asset, ci_mise_digest, ci_storage,
    };
    use std::fmt::Write;
    let mut table = String::from("ci_install_choice() {\n    case $1 in\n");
    let mut row = |key: String, action: &str| {
        writeln!(table, "        {key}) choice={action} ;;").expect("writing a String");
    };
    for available in [false, true] {
        for hosted in [false, true] {
            row(
                format!("manager-{}{}", u8::from(available), u8::from(hosted)),
                ci_manager(available, hosted),
            );
        }
    }
    for platform in ["Darwin/arm64", "Linux/x86_64"] {
        let asset = ci_mise_asset(platform).expect("registered platform");
        let digest = ci_mise_digest(asset).expect("registered asset");
        row(
            format!("platform-{platform}"),
            &format!("{asset}; digest={digest}"),
        );
    }
    for (storage, links) in storage_link_rows(check_storage_and_links).into_iter() {
        for inside in storage {
            row(format!("storage-{}", u8::from(inside)), ci_storage(inside));
        }
        for (symlink, same_target) in links {
            row(
                format!("link-{}{}", u8::from(symlink), u8::from(same_target)),
                ci_link(symlink, same_target),
            );
        }
    }
    table.push_str("        *) choice=unsupported ;;\n    esac\n}\n");
    table
}

/// Publish the links after the caller has selected its local or hosted manager.
/// Execute the same registered link operation with an existing mise or a
/// checksum-checked, short-lived manager from the hosted platform recipe.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 014a4f1e8a0a5106303964005c7c191ab4e5ae1615558f35b109b911033b72c7 Provide the public installation callback to with_ci_manager.
pub fn ci_install_tools(tools: &[std::ffi::OsString]) -> Result<u8, String> {
    with_ci_manager(
        "bootstrap-mise.",
        None,
        |manager, _, hosted, cleanup_line| {
            link_tools_at(manager, tools, None, hosted, cleanup_line, None)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary abc40a0cbc3897c407efa19c6b460c86029e563034e529d58768cf5ece79eb5a Format the observed public shell path, line and diagnostic using entry_style.
fn entry_message(line: u32, message: &str) -> String {
    let path = std::env::var_os("CHRONO_PUBLIC_SH_ENTRY");
    let style = entry_style(path.is_some(), cfg!(target_os = "macos"));
    let path = path.as_deref().unwrap_or_default();
    match style {
        EntryStyle::Mac => format!("{}: line {line}: {message}", Path::new(path).display()),
        EntryStyle::Posix => format!("{}: {line}: {message}", Path::new(path).display()),
        EntryStyle::Plain => message.to_owned(),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 229512c7a64ab6a1aad13f0f0e5bee5fdaf09507f3cf18badfbbeb1f94a1a25f Launch Command and supply lookup_failure, PATH search and shell rendering to entry_failure.
fn entry_output(command: &mut Command, line: u32) -> Result<std::process::Output, String> {
    use std::os::unix::process::ExitStatusExt;
    command.output().or_else(|e| {
        let program = PathBuf::from(command.get_program());
        let failure = lookup_failure(
            std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some(),
            e.kind() == io::ErrorKind::NotFound,
            e.kind() == io::ErrorKind::PermissionDenied,
            cfg!(target_os = "macos"),
            program.components().count() == 1,
        );
        entry_failure(
            program,
            failure,
            |name| {
                std::env::var_os("PATH").and_then(|p| {
                    std::env::split_paths(&p)
                        .map(|dir| dir.join(name))
                        .find(|candidate| candidate.exists())
                })
            },
            |program, reason, code| {
                eprintln!(
                    "{}",
                    entry_message(line, &format!("{}: {reason}", program.display()))
                );
                std::process::Output {
                    status: std::process::ExitStatus::from_raw(i32::from(code) << 8),
                    stdout: Vec::new(),
                    stderr: Vec::new(),
                }
            },
            || e.to_string(),
        )
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c8ecf6feac84e96e61a415cd61c2b9d1203f95fd1da5bb19e17d194c9fac9e6b Supply inherited streams and the process exit or signal to shell_exit.
fn entry_run(command: &mut Command, line: u32) -> Result<u8, String> {
    use std::os::unix::process::ExitStatusExt;
    let status = entry_output(
        command
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit()),
        line,
    )?
    .status;
    Ok(crate::verified_bindings::native_policy::shell_exit(
        status.code(),
        status.signal(),
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary aa4b9fe55e34554df841a17e42a2560dfc36c2da05033494f45ad2a13c9b69e4 Print the parameter diagnostic returned by parameter.
fn missing_parameter(line: u32, name: &str, required: Option<&str>) -> u8 {
    let mac = cfg!(target_os = "macos");
    let (detail, code) = parameter(mac, required);
    eprintln!("{}", entry_message(line, &format!("{name}: {detail}")));
    code
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentInstall {
    #[serde(default)]
    replace_existing_query: bool,
    stage_prefix: String,
    recipe: Option<PathBuf>,
    filter: Option<ComponentFilter>,
    system_binutils: Option<ComponentBinutils>,
    coreutils_line: Option<u32>,
    rustc_binding: Option<CompilerBinding>,
    #[serde(default)]
    generic_fixed_tools: Vec<String>,
    #[serde(default)]
    generic_fixed_error: bool,
    #[serde(default)]
    fixed_components_switch: bool,
    #[serde(default)]
    accept_tool_arguments: bool,
    tools: Vec<String>,
    lines: ComponentLines,
    fixed_lines: std::collections::BTreeMap<String, u32>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentFilter {
    tools: Vec<String>,
    common_http_prefix: bool,
    awk_line: u32,
    awk_end_line: u32,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentBinutils {
    version: String,
    source: String,
    platform_line: u32,
    query_line: u32,
    source_line: u32,
    update_line: u32,
    install_line: u32,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CompilerBinding {
    resolve_line: u32,
    link_line: u32,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 525b125e3a23909b3b2c61ace3413d4beef1dc8a17341067b16ff7d2b793eb79 Iterate native PATH components and supply file and EXEC_OK probes to executable_probe.
fn path_has_program(name: &str) -> bool {
    let paths = std::env::var_os("PATH").unwrap_or_default();
    std::env::split_paths(&paths).any(|dir| {
        let path = dir.join(name);
        executable_probe(path.is_file(), || {
            rustix::fs::access(&path, rustix::fs::Access::EXEC_OK).is_ok()
        })
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e101c06b6555e2a65f815e99d1e43f2be618657ec4fe38ea6c5fb0853a631dc2 Set the native trusted directory through configure_path.
fn staged_command(name: &str, directory: Option<&Path>) -> Command {
    configure_path(Command::new(name), directory, |mut command, path| {
        command.env("MISE_TRUSTED_CONFIG_PATHS", path);
        command
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary defbfdef51f84b1c8dd6ed8e4b59f3a4c6f44ca2c023455f912c5a113d3cc2b6 Supply filter_names and refresh_command with native awk, sed, pipe and worker operations.
fn refresh_component_recipe(
    plan: &ComponentInstall,
    recipe: &Path,
    stage: &Path,
) -> Result<u8, String> {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::process::ExitStatusExt;
    let mut expression =
        component_recipe_prefix(plan.filter.is_some(), plan.replace_existing_query)
            .as_bytes()
            .to_vec();
    expression.extend_from_slice(stage.file_name().unwrap_or_default().as_bytes());
    expression.extend_from_slice(br#""|"#);
    let file = fs::File::create(stage.join("mise.toml")).map_err(|e| e.to_string())?;
    let mut sed = Command::new("sed");
    sed.arg(std::ffi::OsString::from_vec(expression))
        .stdout(file)
        .stderr(Stdio::inherit());
    let out = refresh_command(
        sed,
        plan.filter.as_ref(),
        |mut sed, filter| {
            let names = filter_names(
                filter.common_http_prefix,
                || format!("http:({})", filter.tools.join("|")),
                || {
                    let ids: Vec<_> = filter
                        .tools
                        .iter()
                        .map(|tool| format!("http:{tool}"))
                        .collect();
                    format!("({})", ids.join("|"))
                },
            );
            let program = format!(
                "\n        /^\\[tools\\./ {{ selected = ($0 ~ /^\\[tools\\.\"{names}\"(\\]|\\.)/) }}\n        selected {{ print }}\n    "
            );
            let (reader, writer) = std::io::pipe().map_err(|e| e.to_string())?;
            // Both stages run concurrently. The original pipeline reports the last
            // stage's status, also when awk prints an error and closes its writer.
            std::thread::scope(|scope| {
                let awk = scope.spawn(move || {
                    entry_output(
                        Command::new("awk")
                            .arg(program)
                            .arg(recipe)
                            .stdin(Stdio::inherit())
                            .stdout(writer)
                            .stderr(Stdio::inherit()),
                        filter_error_line(
                            cfg!(target_os = "macos"),
                            filter.awk_line,
                            filter.awk_end_line,
                        ),
                    )
                });
                let result = entry_output(sed.stdin(reader), plan.lines.refresh);
                drop(sed);
                let worker = awk
                    .join()
                    .map_err(|_| "awk worker did not finish".to_string())
                    .and_then(|r| r);
                pipeline(result, worker)
            })
        },
        |mut sed| entry_output(sed.arg(recipe).stdin(Stdio::inherit()), plan.lines.refresh),
    )?;
    Ok(crate::verified_bindings::native_policy::shell_exit(
        out.status.code(),
        out.status.signal(),
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 975ec8cf4cb4e29048da8c35dd5780cea587168f2cb0ed8b56ed1f2b6a56ca02 Supply uname, dpkg-query, stage file and apt commands to package_update and on_success.
fn prepare_component_binutils(
    plan: &ComponentBinutils,
    stage: &Path,
    line: &mut u32,
) -> Result<u8, String> {
    use std::io::Write;
    let command = |name| staged_command(name, Some(stage));
    let platform = entry_output(
        command("uname").arg("-s").stderr(Stdio::inherit()),
        plan.platform_line,
    )?;
    package_update(
        &platform.stdout[..command_path_end(&platform.stdout)],
        plan.version.as_bytes(),
        || {
            let mut query = entry_output(
                command("dpkg-query")
                    .args(["-W", "-f=${Version}", "binutils-x86-64-linux-gnu"])
                    .stderr(Stdio::inherit()),
                plan.query_line,
            )?;
            query.stdout.truncate(command_path_end(&query.stdout));
            Ok(query.stdout)
        },
        || {
            *line = plan.source_line;
            let list = stage.join("binutils.list");
            let mut file = fs::File::create(&list).map_err(|error| error.to_string())?;
            writeln!(file, "{}", plan.source).map_err(|error| error.to_string())?;
            drop(file);
            let mut source_list = std::ffi::OsString::from("Dir::Etc::sourcelist=");
            source_list.push(list);
            let apt = || {
                let mut cmd = command("sudo");
                cmd.args(["apt-get", "-o"]).arg(&source_list).args([
                    "-o",
                    "Dir::Etc::sourceparts=-",
                    "-o",
                    "APT::Get::List-Cleanup=false",
                ]);
                cmd
            };
            *line = plan.update_line;
            on_success(entry_run(apt().arg("update"), *line), || {
                *line = plan.install_line;
                entry_run(
                    apt()
                        .args([
                            "install",
                            "--yes",
                            "--no-remove",
                            "--no-install-recommends",
                            "--allow-downgrades",
                        ])
                        .arg(format!("binutils={}", plan.version)),
                    *line,
                )
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentLines {
    stage: u32,
    refresh: u32,
    platform: u32,
    platform_error: u32,
    download: u32,
    checksum: u32,
    chmod: u32,
    bin: u32,
    tool_loop: u32,
    fixed_path: u32,
    case_path: Option<u32>,
    invalid_path: u32,
    install: u32,
    which: u32,
    link: u32,
    path: u32,
    done: u32,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 319b697aad2573d540e513adf28df9e27a720c34a3b3019663bbe6b18502cafd Decode the plan and read working directories for component_directory, optional_step and prepare_links.
pub fn ci_install_component(request: &Path, args: &[std::ffi::OsString]) -> Result<u8, String> {
    let bytes = fs::read(request).map_err(|error| error.to_string())?;
    let plan: ComponentInstall =
        serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
    validate_plan(
        plan.stage_prefix.as_bytes(),
        plan.recipe.as_ref().map(|recipe| {
            !recipe.as_os_str().is_empty()
                && recipe
                    .components()
                    .all(|part| matches!(part, std::path::Component::Normal(_)))
        }),
        plan.filter.as_ref().map(|filter| filter.tools.as_slice()),
    )?;
    let tools: Vec<std::ffi::OsString> = plan.tools.iter().map(Into::into).collect();
    let requested = use_component_arguments(plan.accept_tool_arguments, args.len()).then_some(args);
    for declaration in &plan.tools {
        when_present(declaration.split_once('='), |(name, _)| {
            diagnostic_line(plan.fixed_lines.contains_key(name), name)
        })?;
    }
    let cwd = std::env::var_os("PWD")
        .filter(|p| {
            Path::new(p).metadata().is_ok_and(|m| {
                use std::os::unix::fs::MetadataExt;
                Path::new(".")
                    .metadata()
                    .is_ok_and(|c| same_directory(c.dev(), c.ino(), m.dev(), m.ino()))
            })
        })
        .map(PathBuf::from)
        .unwrap_or(std::env::current_dir().map_err(|e| e.to_string())?);
    run_ci_manager(
        &plan.stage_prefix,
        None,
        Some(&plan),
        |manager, stage, hosted, cleanup_line| {
            let directory = component_directory(plan.recipe.is_some(), stage, cwd.as_path());
            let prepared = optional_step(plan.coreutils_line, |line| {
                let mac =
                    std::env::var_os("RUNNER_OS").as_deref() == Some(std::ffi::OsStr::new("macOS"));
                let unit = std::env::var_os("GITHUB_JOB").as_deref()
                    == Some(std::ffi::OsStr::new("unit_ci"));
                prepare_links(
                    Some(line),
                    mac,
                    unit,
                    mac && unit && path_has_program("gtimeout"),
                    || {
                        *cleanup_line = line;
                        entry_run(
                            staged_command("brew", hosted.then_some(directory))
                                .args(["install", "coreutils"]),
                            line,
                        )
                    },
                )
            });
            on_success(prepared, || {
                link_tools_at(
                    manager,
                    &tools,
                    requested,
                    false,
                    cleanup_line,
                    Some((&plan, directory, hosted)),
                )
            })
        },
    )
}

/// Resolve the manager and retain its temporary directory throughout the installation.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 33bc8b7162590260243d236bb0cd0336aac59bf7bf8936102abb5ff69bbfa287 Pass the caller OS string and installation callback to run_ci_manager without a component recipe.
pub(crate) fn with_ci_manager(
    stage_prefix: &str,
    data_directory: Option<&std::ffi::OsStr>,
    install: impl FnOnce(&std::ffi::OsStr, Option<&Path>, bool, &mut u32) -> Result<u8, String>,
) -> Result<u8, String> {
    run_ci_manager(stage_prefix, data_directory, None, install)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ae47ee10fa6add011fb80afda52b382d4f238d0e015fc439c6e86fcae6e2cfae Observe environment and file state, launch commands and keep the tempdir alive for start_manager, stage_location, refreshed_manager, bind_manager and cleanup_result.
fn run_ci_manager(
    stage_prefix: &str,
    data_directory: Option<&std::ffi::OsStr>,
    component: Option<&ComponentInstall>,
    install: impl FnOnce(&std::ffi::OsStr, Option<&Path>, bool, &mut u32) -> Result<u8, String>,
) -> Result<u8, String> {
    use crate::verified_bindings::{ci_mise_asset, ci_mise_digest};
    use std::ffi::OsStr;
    use std::io::Write;
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;

    let hosted = std::env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
    let available = path_has_program("mise");
    // The macOS shell attributes an EXIT trap to the active compound command.
    let mut cleanup_line = 20;
    let manager_mode = ci_manager(available, hosted);
    let recipe = component.and_then(|plan| plan.recipe.as_deref());
    let staged_recipe = stage_component_recipe(recipe.is_some(), hosted);
    let install = match start_manager(
        choose_manager(available, hosted, recipe.is_some()),
        install,
        |run| run(OsStr::new("mise"), None, hosted, &mut cleanup_line),
    )? {
        Ok(install) => install,
        Err(code) => return Ok(code),
    };
    let configured = |tool: &str| {
        configure_path(Command::new(tool), data_directory, |mut cmd, path| {
            cmd.env("MISE_DATA_DIR", path);
            cmd
        })
    };
    let platform_asset = |trusted: Option<&Path>| -> Result<(&str, &str), String> {
        let uname = |option| -> Result<String, String> {
            let mut command = configure_path(configured("uname"), trusted, |mut cmd, path| {
                cmd.env("MISE_TRUSTED_CONFIG_PATHS", path);
                cmd
            });
            let out = entry_output(
                command.arg(option).stderr(Stdio::inherit()),
                component.map_or(25, |p| p.lines.platform),
            )?;
            let end = command_path_end(&out.stdout);
            Ok(String::from_utf8_lossy(&out.stdout[..end]).into_owned())
        };
        let platform = format!("{}/{}", uname("-s")?, uname("-m")?);
        let asset = ci_mise_asset(&platform).ok_or("Unsupported runner platform")?;
        Ok((
            asset,
            ci_mise_digest(asset).ok_or("Unsupported runner platform")?,
        ))
    };
    let early_asset = selected(!staged_recipe, || platform_asset(None))?;
    let stage_line = component.map_or(28, |p| p.lines.stage);
    let public_entry =
        data_directory.is_none() && std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some();
    let mut native_stage = None;
    let stage = match stage_location(
        std::env::var_os("RUNNER_TEMP"),
        public_entry,
        staged_recipe,
        || missing_parameter(stage_line, "RUNNER_TEMP", None),
        |temp| {
            use std::os::unix::ffi::OsStringExt;
            let parent = PathBuf::from(temp);
            let out = entry_output(
                Command::new("mktemp")
                    .arg("-d")
                    .arg(parent.join(format!("{stage_prefix}XXXXXXXX")))
                    .stderr(Stdio::inherit()),
                stage_line,
            )?;
            accept_stage(
                out.status.success(),
                crate::verified_bindings::native_policy::shell_exit(
                    out.status.code(),
                    out.status.signal(),
                ),
                || {
                    let mut bytes = out.stdout;
                    bytes.truncate(command_path_end(&bytes));
                    let path = PathBuf::from(std::ffi::OsString::from_vec(bytes));
                    check_stage(
                        path.parent() == Some(parent.as_path()),
                        path.file_name().is_some_and(|n| {
                            n.as_encoded_bytes().starts_with(stage_prefix.as_bytes())
                        }),
                        path.symlink_metadata().is_ok_and(|m| m.is_dir()),
                    )?;
                    Ok(path)
                },
            )
        },
        |temp| {
            let dir = tempfile::Builder::new()
                .prefix(stage_prefix)
                .rand_bytes(8)
                .tempdir_in(temp)
                .map_err(|e| e.to_string())?;
            Ok(native_stage.insert(dir).path().to_owned())
        },
    )? {
        Ok(path) => path,
        Err(code) => return Ok(code),
    };
    let mut exported: Option<PathBuf> = None;
    let install = || -> Result<u8, String> {
        let decision = optional_refresh(component.zip(recipe), |(plan, recipe)| {
            cleanup_line = plan.lines.refresh;
            stage_after_refresh(
                refresh_component_recipe(plan, recipe, &stage),
                || {
                    exported = Some(stage.clone());
                    optional_step(plan.system_binutils.as_ref(), |binutils| {
                        prepare_component_binutils(binutils, &stage, &mut cleanup_line)
                    })
                },
                manager_mode == "existing",
            )
        })?;
        let install = match refreshed_manager(decision, install, |run| {
            run(OsStr::new("mise"), Some(&stage), hosted, &mut cleanup_line)
        })? {
            Ok(install) => install,
            Err(code) => return Ok(code),
        };
        let trusted = recipe.map(|_| stage.as_path());
        cleanup_line = component
            .filter(|_| trusted.is_some())
            .map_or(cleanup_line, |p| p.lines.platform_error);
        let configured = |name: &str| {
            configure_path(configured(name), trusted, |mut cmd, path| {
                cmd.env("MISE_TRUSTED_CONFIG_PATHS", path);
                cmd
            })
        };
        let (asset, digest) = manager_asset(early_asset, || platform_asset(Some(&stage)))?;
        let manager = stage.join("mise");
        let url = format!(
            "https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-{asset}"
        );
        let url = request_url(
            url,
            component.is_some_and(|p| p.filter.is_some()),
            &stage.file_name().unwrap_or_default().to_string_lossy(),
        );
        let mut download = configured("curl");
        download.args(download_flags(data_directory.is_some(), &url));
        let download_line = component.map_or(31, |p| p.lines.download);
        cleanup_line = active_line(component.is_some(), cleanup_line, download_line);
        let downloaded = entry_run(download.arg(&manager), download_line);
        let line = std::cell::Cell::new(cleanup_line);
        let result = bind_manager(
            downloaded,
            || {
                use std::io::Seek;
                let mut input = tempfile::tempfile().map_err(|e| e.to_string())?;
                writeln!(input, "{digest}  mise").map_err(|e| e.to_string())?;
                input.rewind().map_err(|e| e.to_string())?;
                let checksum_line = component.map_or(32, |p| p.lines.checksum);
                line.set(active_line(component.is_some(), line.get(), checksum_line));
                let checksum = entry_output(
                    configured("shasum")
                        .args(["-a", "256", "-c", "-"])
                        .current_dir(&stage)
                        .stdin(input)
                        .stdout(Stdio::inherit())
                        .stderr(Stdio::inherit()),
                    checksum_line,
                )?
                .status;
                Ok(crate::verified_bindings::native_policy::shell_exit(
                    checksum.code(),
                    checksum.signal(),
                ))
            },
            || {
                set_manager_mode(
                    public_entry,
                    || {
                        let chmod_line = component.map_or(33, |p| p.lines.chmod);
                        line.set(active_line(component.is_some(), line.get(), chmod_line));
                        entry_run(configured("chmod").arg("700").arg(&manager), chmod_line)
                    },
                    || {
                        fs::set_permissions(&manager, fs::Permissions::from_mode(0o700))
                            .map_err(|e| e.to_string())
                    },
                )
            },
            || {
                exported = export_directory(
                    component.is_some(),
                    recipe.is_some(),
                    hosted,
                    exported.take(),
                    || std::env::var_os("PWD").map(PathBuf::from),
                );
                let mut active = line.get();
                let result = install(manager.as_os_str(), Some(&stage), hosted, &mut active);
                line.set(active);
                result
            },
        );
        cleanup_line = line.get();
        result
    };
    let result = install();
    cleanup_result(
        result,
        public_entry || staged_recipe,
        cleanup_line,
        cfg!(target_os = "macos"),
        |message| eprintln!("{message}"),
        |trap_line| {
            let mut remove =
                configure_path(Command::new("rm"), exported.as_ref(), |mut cmd, path| {
                    cmd.env("MISE_TRUSTED_CONFIG_PATHS", path);
                    cmd
                });
            entry_run(remove.args(["-rf", "--"]).arg(stage), trap_line)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e1d8f4518e1bd10d4a00fde13d35e8e33bc592372c85e1567896d9db42f1cf9c Pass native tool arguments and the trust setting to link_tools_at.
pub fn ci_link_tools(
    manager: &std::ffi::OsStr,
    tools: &[std::ffi::OsString],
    trust_checkout: bool,
) -> Result<u8, String> {
    link_tools_at(manager, tools, None, trust_checkout, &mut 0, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 771595e8f373ab070c0e115bba4edac44b1ca2e1831f938fffa812b2234664a6 Supply native tool names, environment, permissions and command observations to link_source, missing_output, admit_fixed, publish_path and finish_links.
fn link_tools_at(
    manager: &std::ffi::OsStr,
    tools: &[std::ffi::OsString],
    requested: Option<&[std::ffi::OsString]>,
    trust_checkout: bool,
    cleanup_line: &mut u32,
    component: Option<(&ComponentInstall, &Path, bool)>,
) -> Result<u8, String> {
    use std::ffi::{OsStr, OsString};
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::process::ExitStatusExt;

    // verus-boundary bf4ff0f7e34e2fd41dd4912bb8e5feb8b3fbbec5bb195edc9ad1dda3c04350f5 Decode Unix exit and signal observations for shell_exit.
    fn exit(status: std::process::ExitStatus) -> u8 {
        crate::verified_bindings::native_policy::shell_exit(status.code(), status.signal())
    }

    let hosted = std::env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
    let fixed = fixed_selection(
        component.is_some_and(|(plan, _, _)| plan.fixed_components_switch),
        hosted,
        || std::env::var_os("CHRONO_CI_FIXED_COMPONENTS").as_deref() == Some(OsStr::new("1")),
    );
    let path_file = std::env::var_os("GITHUB_PATH").filter(|path| !path.is_empty());
    let links = Path::new(".chrono-harness/bin");
    let lines = component.map(|(p, _, _)| &p.lines);
    let configured = |name: &OsStr| {
        configure_path(
            Command::new(name),
            component.filter(|(_, _, hosted)| *hosted),
            |mut cmd, (_, dir, _)| {
                cmd.env("MISE_TRUSTED_CONFIG_PATHS", dir);
                cmd
            },
        )
    };
    *cleanup_line = lines.map_or(45, |l| l.bin);
    let status = entry_run(
        configured(OsStr::new("mkdir")).arg("-p").arg(links),
        *cleanup_line,
    )?;
    if status != 0 {
        return Ok(status);
    }

    let items = requested.unwrap_or(tools);
    let line = std::cell::Cell::new(*cleanup_line);
    let sequence = link_sequence(items.len(), |index| -> Result<Option<u8>, String> {
        let item = &items[index];
        line.set(lines.map_or(46, |l| l.tool_loop));
        let declaration = if requested.is_some() {
            // The shell matches fixed Action outputs against the caller's exact name.
            tools
                .iter()
                .filter_map(|value| value.to_str())
                .find(|value| {
                    let name = value.split_once('=').map_or(*value, |(name, _)| name);
                    item == OsStr::new(name)
                })
        } else {
            Some(item.to_str().ok_or("invalid CI tool declaration")?)
        };
        let (name, variable) = tool_declaration(
            declaration.map(|value| value.split_once('=').unwrap_or((value, ""))),
            || {
                format!(
                    "invalid CI tool declaration: {}",
                    declaration.unwrap_or_default()
                )
            },
        )?;
        let tool = if requested.is_some() {
            item.as_os_str()
        } else {
            OsStr::new(name)
        };
        let executable = link_source(
            fixed,
            !variable.is_empty(),
            || {
                let Some(value) = std::env::var_os(variable).filter(|v| !v.is_empty()) else {
                    let subject = if component.is_some_and(|(plan, _, _)| {
                        plan.generic_fixed_error
                            || plan.generic_fixed_tools.iter().any(|tool| tool == name)
                    }) {
                        "executable"
                    } else {
                        name
                    };
                    let detail = format!("missing fixed {subject} from the installation Action");
                    let diagnostic = component.map(|(p, _, _)| {
                        (
                            p.fixed_lines[name],
                            p.recipe.is_some() || manager != OsStr::new("mise"),
                        )
                    });
                    let public_line = event_path(
                        component.is_none() && std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some(),
                        || {
                            let order = [
                                "chrono-ci",
                                "chrono-host-bootstrap",
                                "chrono-harness",
                                "chrono-worktree",
                                "chrono-diagnostics",
                                "chrono-judge-ci",
                                "chrono-judge-routes",
                                "chrono-judge-registration",
                                "chrono-judge-projects",
                                "chrono-judge-filemap",
                            ];
                            order
                                .iter()
                                .position(|tool| *tool == name)
                                .map(|index| 50 + index as u32)
                        },
                    );
                    return missing_output(
                        diagnostic,
                        public_line,
                        cfg!(target_os = "macos"),
                        |at| {
                            line.set(at);
                            missing_parameter(at, variable, Some(&detail))
                        },
                        || format!("{variable}: {detail}"),
                    )
                    .map(Err);
                };
                let mut prefix = match fixed_temp(
                    std::env::var_os("RUNNER_TEMP"),
                    std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some(),
                    || {
                        line.set(lines.map_or(63, |l| l.case_path.unwrap_or(l.fixed_path)));
                        missing_parameter(line.get(), "RUNNER_TEMP", None)
                    },
                )? {
                    Ok(prefix) => prefix,
                    Err(code) => return Ok(Err(code)),
                };
                prefix.push("/chrono-component.");
                let state = fixed_tool(
                    value.as_bytes(),
                    prefix.as_bytes(),
                    format!("/{name}").as_bytes(),
                    || rustix::fs::access(Path::new(&value), rustix::fs::Access::EXEC_OK).is_ok(),
                );
                admit_fixed(
                    state,
                    value,
                    || {
                        line.set(lines.map_or(65, |l| l.invalid_path));
                        format!("Invalid verified executable path for {name}")
                    },
                    || line.set(lines.map_or(63, |l| l.fixed_path)),
                )
            },
            || {
                let manager_command = || -> Result<Command, String> {
                    let mut command = configured(manager);
                    if let Some((plan, directory, _)) = component {
                        if plan.recipe.is_some() {
                            command.arg("-C").arg(directory);
                        }
                    }
                    if trust_checkout {
                        let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
                        command.env("MISE_TRUSTED_CONFIG_PATHS", cwd);
                    }
                    Ok(command)
                };
                let which = || -> Result<Command, String> {
                    let mut command = manager_command()?;
                    command.arg("which").arg(tool).stdout(Stdio::piped());
                    Ok(command)
                };
                let found = which()?
                    .stderr(Stdio::null())
                    .output()
                    .map_err(|e| e.to_string())?;
                let resolved = resolve_tool(
                    found.status.success(),
                    found.stdout,
                    || {
                        let mut package = OsString::from("http:");
                        package.push(tool);
                        entry_run(
                            manager_command()?.arg("install").arg(package),
                            lines.map_or(68, |l| l.install),
                        )
                    },
                    || {
                        let found = entry_output(
                            which()?.stderr(Stdio::inherit()),
                            lines.map_or(69, |l| l.which),
                        )?;
                        Ok((found.status.success(), exit(found.status), found.stdout))
                    },
                )?;
                Ok(resolved.map(|mut bytes| {
                    bytes.truncate(command_path_end(&bytes));
                    OsString::from_vec(bytes)
                }))
            },
        )?;
        let executable = match executable {
            Ok(path) => path,
            Err(status) => return Ok(Some(status)),
        };
        let mut destination = OsString::from(".chrono-harness/bin/");
        destination.push(tool);
        let linked = entry_run(
            configured(OsStr::new("ln"))
                .arg("-sfn")
                .arg(&executable)
                .arg(destination),
            lines.map_or(71, |l| l.link),
        );
        publish_path(linked, path_file.as_ref(), |path| {
            let output = match fs::OpenOptions::new().create(true).append(true).open(path) {
                Ok(file) => file,
                Err(error) if std::env::var_os("CHRONO_PUBLIC_SH_ENTRY").is_some() => {
                    let path = Path::new(path).display();
                    let text = error.to_string();
                    let reason = text.split(" (os error ").next().unwrap_or(&text);
                    let (status, prefix, reason) = path_diagnostic(
                        cfg!(target_os = "macos"),
                        error.kind() == io::ErrorKind::NotFound,
                        reason,
                    );
                    let message = format!("{prefix}{path}: {reason}");
                    eprintln!("{}", entry_message(lines.map_or(73, |l| l.path), &message));
                    return Ok(status);
                }
                Err(error) => return Err(error.to_string()),
            };
            let status = exit(
                entry_output(
                    configured(OsStr::new("dirname"))
                        .arg(executable)
                        .stdin(Stdio::inherit())
                        .stdout(output)
                        .stderr(Stdio::inherit()),
                    lines.map_or(73, |l| l.path),
                )?
                .status,
            );
            Ok(status)
        })
    });
    let result = finish_links(
        sequence,
        component.and_then(|(plan, _, _)| plan.rustc_binding.as_ref()),
        |binding| {
            line.set(binding.resolve_line);
            let out = entry_output(
                configured(OsStr::new("rustup"))
                    .env_remove("RUSTUP_TOOLCHAIN")
                    .args(["which", "rustc"])
                    .stderr(Stdio::inherit()),
                binding.resolve_line,
            )?;

            compiler_link(out.status.success(), exit(out.status), || {
                line.set(binding.link_line);
                let path =
                    std::ffi::OsStr::from_bytes(&out.stdout[..command_path_end(&out.stdout)]);
                entry_run(
                    configured(OsStr::new("ln"))
                        .arg("-sfn")
                        .arg(path)
                        .arg(".chrono-harness/bin/rustc"),
                    line.get(),
                )
            })
        },
        || line.set(lines.map_or(76, |l| l.done)),
    );
    *cleanup_line = line.get();
    result
}
