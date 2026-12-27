//! Dispatch the component's original check command and select its native build steps.
use super::artifact_identity::equal_bytes;
use super::managed_check as checks;
use vstd::prelude::*;

verus! {
pub fn fixture_exit<P:FnOnce()->i32>(result:Result<u8,u8>,pending:P) -> (code:u8)
    requires pending.requires(()),
    ensures match result {
        Err(e)=>code==e,
        Ok(status)=>exists|signal:i32| #[trigger] pending.ensures((),signal) &&
            (signal==0 ==> code==status) && (signal!=0 ==> code!=0) &&
            (1<=signal<=127 ==> code as int==128+signal as int),
    },
{
    match result {
        Err(e)=>e,
        Ok(status)=>stop_after_wait(status,pending()),
    }
}

pub fn token_width(bytes:&[u8]) -> (n:usize)
    requires bytes.len()>0,
    ensures 1<=n<=bytes.len(),
        n == if bytes.len()>=2 && bytes@[0]==b'%' {
            if bytes.len()>=4 && (bytes@[1]==b'1' || bytes@[1]==b'2') && bytes@[2]==b'$' {4usize} else {2usize}
        } else {1usize},
{
    if bytes.len()<2 || bytes[0]!=b'%' {return 1;}
    if bytes.len()>=4 && (bytes[1]==b'1' || bytes[1]==b'2') && bytes[2]==b'$' {4} else {2}
}

pub fn source_argument(text:&mut String,path:&str)
    ensures final(text)@==old(text)@.push(' ')+path@,
{
    text.push(' ');
    text.push_str(path);
}

pub fn check_consumers<G:Fn(usize)->u8,D:FnOnce(usize)>(count:usize,grep:G,missing:D) -> (code:u8)
    requires forall|i:usize| i<count ==> grep.requires((i,)),
        forall|i:usize| i<count ==> missing.requires((i,)),
    ensures (code==0 && forall|j:usize| j<count ==> grep.ensures((j,),0u8)) ||
        (code==1 && exists|i:usize| i<count && #[trigger] missing.ensures((i,),()) &&
            (exists|e:u8| e!=0 && grep.ensures((i,),e)) &&
            forall|j:usize| j<i ==> grep.ensures((j,),0u8)),
{
    let mut i=0;
    while i<count
        invariant i<=count,forall|j:usize| j<count ==> grep.requires((j,)),
            forall|j:usize| j<count ==> missing.requires((j,)),
            forall|j:usize| j<i ==> grep.ensures((j,),0u8),
        decreases count-i,
    {
        let found=grep(i);
        if consumer_exit(found)!=0 {
            missing(i);
            assert(exists|e:u8| e!=0 && grep.ensures((i,),e));
            return 1;
        }
        i+=1;
    }
    0
}

pub fn test_setup<G,R:FnOnce(G)->u8>(selection:Option<u8>,runner:Option<G>,fixture:R) -> (code:u8)
    requires forall|g:G| fixture.requires((g,)),
    ensures if selection.is_some() && selection.unwrap()!=0 {code==selection.unwrap()}
        else {match runner {None=>code==0,Some(g)=>fixture.ensures((g,),code)}},
{
    if let Some(status)=selection {
        if status!=0 {return status;}
    }
    match runner {None=>0,Some(g)=>fixture(g)}
}

pub fn closure_failure<E,W:FnOnce(E),M:FnOnce(),I:FnOnce(String)>(
    error:ClosureError<E>,write:W,missing:M,invalid:I) -> (code:u8)
    requires forall|e:E| write.requires((e,)),missing.requires(()),
        forall|s:String| invalid.requires((s,)),
    ensures match error {
        ClosureError::Exit(c)=>code==c,
        ClosureError::Write(e)=>code==1 && write.ensures((e,),()),
        ClosureError::Missing=>code==5 && missing.ensures((),()),
        ClosureError::Invalid(s)=>code==5 && invalid.ensures((s,),()),
    },
{
    match error {
        ClosureError::Exit(c)=>c,
        ClosureError::Write(e)=>{write(e);1},
        ClosureError::Missing=>{missing();5},
        ClosureError::Invalid(s)=>{invalid(s);5},
    }
}

pub fn fixture_action<S,F:FnOnce(S)->Result<u8,u8>,D:FnOnce(S)->u8,L:FnOnce(S)->u8,R:FnOnce(S)->Result<u8,u8>>(
    state:S,step:FixtureStep,find:F,directory:D,link:L,runner:R) -> (result:Result<u8,u8>)
    requires find.requires((state,)),directory.requires((state,)),link.requires((state,)),runner.requires((state,)),
    ensures match step {
        FixtureStep::Find=>find.ensures((state,),result),
        FixtureStep::Directory=>result.is_ok() && directory.ensures((state,),result->Ok_0),
        FixtureStep::Link=>result.is_ok() && link.ensures((state,),result->Ok_0),
        FixtureStep::Runner=>runner.ensures((state,),result),
    },
{
    match step {
        FixtureStep::Find=>find(state),
        FixtureStep::Directory=>Ok(directory(state)),
        FixtureStep::Link=>Ok(link(state)),
        FixtureStep::Runner=>runner(state),
    }
}

pub fn required_git<T,M:FnOnce()>(git:Option<T>,missing:M) -> (out:Result<T,u8>)
    requires missing.requires(()),
    ensures match git {None=>out==Err(1u8) && missing.ensures((),()),Some(path)=>out==Ok(path)},
{
    match git {Some(path)=>Ok(path),None=>{missing();Err(1)}}
}

pub fn registration_action<S,F:FnOnce(S)->u8,N:FnOnce(S,Step)->u8,C:FnOnce(S)->u8,
    B:FnOnce(S)->u8,T:FnOnce(S)->u8,D:FnOnce(S)->u8,G:FnOnce(S)->u8,L:FnOnce(S)->u8>(
    state:S,step:RegistrationStep,fixture:F,native:N,closure:C,build:B,find:T,mkdir:D,git:G,cli:L) -> (out:u8)
    requires fixture.requires((state,)),forall|s:Step| native.requires((state,s)),closure.requires((state,)),
        build.requires((state,)),find.requires((state,)),mkdir.requires((state,)),git.requires((state,)),cli.requires((state,)),
    ensures match step {
        RegistrationStep::Fixture=>fixture.ensures((state,),out),
        RegistrationStep::Product=>native.ensures((state,Step::FormatProduct),out),
        RegistrationStep::Tests=>native.ensures((state,Step::FormatTests),out),
        RegistrationStep::Closure=>closure.ensures((state,),out),
        RegistrationStep::Build=>build.ensures((state,),out),
        RegistrationStep::FindGit=>find.ensures((state,),out),
        RegistrationStep::Mkdir=>mkdir.ensures((state,),out),
        RegistrationStep::Git=>git.ensures((state,),out),
        RegistrationStep::Cli=>cli.ensures((state,),out),
        RegistrationStep::Test=>native.ensures((state,Step::Test),out),
        RegistrationStep::Library=>native.ensures((state,Step::SelectLibrary),out),
        RegistrationStep::Sources=>native.ensures((state,Step::CheckSources),out),
    },
{
    use self::RegistrationStep::*;
    match step {
        Fixture=>fixture(state),
        Product=>native(state,Step::FormatProduct),
        Tests=>native(state,Step::FormatTests),
        Closure=>closure(state),
        Build=>build(state),
        FindGit=>find(state),
        Mkdir=>mkdir(state),
        Git=>git(state),
        Cli=>cli(state),
        Test=>native(state,Step::Test),
        Library=>native(state,Step::SelectLibrary),
        Sources=>native(state,Step::CheckSources),
    }
}

/// Apply optional command settings without fabricating a value when a binding is absent.
pub fn command_setting<S,T,F:FnOnce(S,T)->S>(state:S,value:Option<T>,set:F) -> (out:S)
    requires forall|t:T| set.requires((state,t)),
    ensures match value {Some(t)=>set.ensures((state,t),out),None=>out==state},
{
    match value {Some(t)=>set(state,t),None=>state}
}

pub fn command_bindings<T,C>(separate:bool,offline:bool,target:T,consumers:Option<C>,active:bool)
    -> (out:(Option<T>,Option<&'static str>,Option<C>))
    ensures out.0==if separate {None} else {Some(target)},
        out.1==if offline {Some("true")} else {None},
        out.2==if active {consumers} else {None},
{
    let (shared,disconnected,exports)=child_options(separate,offline,consumers.is_some(),active);
    (if shared {Some(target)} else {None},if disconnected {Some("true")} else {None},
        if exports {consumers} else {None})
}

pub fn redirected<T,E,R:FnOnce(T)->u8,D:FnOnce(E)->u8>(file:Result<T,E>,run:R,diagnose:D)
    -> (code:u8)
    requires forall|t:T| run.requires((t,)),forall|e:E| diagnose.requires((e,)),
    ensures match file {Ok(t)=>run.ensures((t,),code),Err(e)=>diagnose.ensures((e,),code)},
{
    match file {Ok(t)=>run(t),Err(e)=>diagnose(e)}
}

pub fn manifest_for<T>(testing:bool,product:T,tests:T) -> (path:T)
    ensures path==if testing {tests} else {product},
{
    if testing {tests} else {product}
}

pub enum PackageSource<'a> { Local(Option<&'a str>),Remote(&'a str),Invalid }

pub fn package_allowed<'a,L,R>(source:PackageSource<'a>,local:L,remote:R) -> (ok:bool)
    where L:FnOnce(&'a str)->bool,R:FnOnce(&'a str)->bool,
    requires forall|s:&'a str| local.requires((s,)),forall|s:&'a str| remote.requires((s,)),
    ensures match source {
        PackageSource::Local(Some(path))=>local.ensures((path,),ok),
        PackageSource::Remote(url)=>remote.ensures((url,),ok),
        _=>!ok,
    },
{
    match source {
        PackageSource::Local(Some(path))=>local(path),
        PackageSource::Remote(url)=>remote(url),
        _=>false,
    }
}

pub fn metadata_exit<M:FnOnce(),P:FnOnce()>(valid:Result<bool,u8>,each:bool,manifest:M,project:P)
    -> (code:u8)
    requires manifest.requires(()),project.requires(()),
    ensures match valid {
        Err(e)=>code==e,
        Ok(true)=>code==0,
        Ok(false)=>code==1 && if each {manifest.ensures((),())} else {project.ensures((),())},
    },
{
    match valid {
        Err(e)=>e,Ok(true)=>0,
        Ok(false)=>{if each {manifest();} else {project();} 1},
    }
}

pub fn directory_action<S,C,K,R,D>(step:DirectoryStep,state:S,create:C,check:K,retain:R,remove:D)
    -> (status:u8)
    where C:FnOnce(S)->u8,K:FnOnce(S)->u8,R:FnOnce(S,u8)->u8,D:FnOnce(S)->u8,
    requires create.requires((state,)),check.requires((state,)),remove.requires((state,)),
        forall|code:u8| retain.requires((state,code)),
    ensures match step {
        DirectoryStep::Create=>create.ensures((state,),status),
        DirectoryStep::Check=>check.ensures((state,),status),
        DirectoryStep::Retain(c)=>retain.ensures((state,c),status),
        DirectoryStep::Remove=>remove.ensures((state,),status),
    },
{
    match step {
        DirectoryStep::Create=>create(state),
        DirectoryStep::Check=>check(state),
        DirectoryStep::Retain(c)=>retain(state,c),
        DirectoryStep::Remove=>remove(state),
    }
}

pub fn allocate_directory<G,T,P,M,C>(mkdir:u8,prepare:P,mktemp:M,claim:C) -> (out:u8)
    where P:FnOnce()->Result<G,u8>,M:FnOnce()->Result<T,u8>,C:FnOnce(G,T)->u8,
    requires prepare.requires(()),mktemp.requires(()),forall|g:G,t:T| claim.requires((g,t)),
    ensures if mkdir!=0 {out==mkdir} else {
        prepare.ensures((),Err::<G,u8>(out)) ||
        exists|g:G| #[trigger] prepare.ensures((),Ok::<G,u8>(g)) && (
            mktemp.ensures((),Err::<T,u8>(out)) ||
            exists|t:T| #[trigger] mktemp.ensures((),Ok::<T,u8>(t)) && claim.ensures((g,t),out))
    },
{
    if mkdir!=0 {return mkdir;}
    let gate=match prepare() {Err(code)=>return code,Ok(g)=>g};
    let path=match mktemp() {Err(code)=>return code,Ok(t)=>t};
    claim(gate,path)
}

pub fn temporary_output<T,E,F:FnOnce(E)->u8>(output:Result<(bool,u8,T),E>,failed:F)
    -> (out:Result<T,u8>)
    requires forall|e:E| failed.requires((e,)),
    ensures match output {
        Err(e)=>out.is_err() && failed.ensures((e,),out->Err_0),
        Ok((success,code,path))=>out==if success {Ok(path)} else {Err(code)},
    },
{
    match output {
        Err(e)=>Err(failed(e)),
        Ok((true,_,path))=>Ok(path),
        Ok((false,code,_))=>Err(code),
    }
}

pub fn with_location<T,L,E,A,B,F>(cwd:Result<T,E>,location:A,run:B,error:F) -> (status:u8)
    where A:FnOnce(&T)->Result<L,E>,B:FnOnce(T,L)->u8,F:FnOnce(E)->u8,
    requires forall|t:&T| location.requires((t,)),forall|t:T,l:L| run.requires((t,l)),forall|e:E| error.requires((e,)),
    ensures match cwd {
        Err(e)=>error.ensures((e,),status),
        Ok(t)=>(exists|e:E| #[trigger] location.ensures((&t,),Err::<L,E>(e)) && error.ensures((e,),status)) ||
            (exists|l:L| #[trigger] location.ensures((&t,),Ok::<L,E>(l)) && run.ensures((t,l),status)),
    },
{
    let t=match cwd {Err(e)=>return error(e),Ok(t)=>t};
    match location(&t) {Err(e)=>error(e),Ok(l)=>run(t,l)}
}

pub fn remember_signal<C:FnOnce(i32,i32),S:FnOnce(i32)>(signal:i32,interrupt:i32,cas:C,store:S)
    requires cas.requires((0i32,signal)),store.requires((signal,)),
    ensures if signal==interrupt {cas.ensures((0i32,signal),())} else {store.ensures((signal,),())},
{
    if signal_if_empty(signal,interrupt) {cas(0,signal);} else {store(signal);}
}

pub fn signal_result<E,F:FnOnce()->E>(code:i32,error:F) -> (out:Result<(),E>)
    requires error.requires(()),
    ensures if code==0 {out==Ok(())} else {out.is_err() && error.ensures((),out->Err_0)},
{
    if code==0 {Ok(())} else {Err(error())}
}

pub fn save_handler<T,E>(saved:&mut Vec<(i32,T)>,signal:i32,installed:Result<Option<T>,E>)
    -> (out:Result<(),E>)
    ensures match installed {
        Err(e)=>out==Err(e) && final(saved)@==old(saved)@,
        Ok(None)=>out==Ok(()) && final(saved)@==old(saved)@,
        Ok(Some(handler))=>out==Ok(()) && final(saved)@==old(saved)@.push((signal,handler)),
    },
{
    if let Some(handler)=installed? {saved.push((signal,handler));}
    Ok(())
}

pub fn observe_signal<F:FnOnce(i32,i32)>(parent:i32,child:Option<i32>,cas:F) -> (next:i32)
    requires forall|n:i32| cas.requires((parent,n)),
    ensures next==if parent==2 && child!=Some(2i32) {0i32} else {parent},
        next!=parent ==> cas.ensures((parent,next),()),
{
    let next=pending_after_wait(parent,child);
    if next!=parent {cas(parent,next);}
    next
}

pub fn finish_signal<F:FnOnce(i32)>(code:u8,signal:i32,raise:F) -> (out:u8)
    requires raise.requires((signal,)),
    ensures if signal==0 {out==code} else {raise.ensures((signal,),()) && out!=0},
        1<=signal<=127 ==> out as int==128+signal as int,
{
    if signal!=0 {raise(signal);}
    stop_after_wait(code,signal)
}

pub fn report_foreground<S,L,O,N,B,P,X>(result:Result<(S,bool,SignalReport),u8>,
    observe:O,name:N,label:B,pipeline:P,exit:X) -> (code:u8)
    where O:FnOnce(&S),N:FnOnce(&S)->Option<L>,B:FnOnce(L),P:FnOnce(&S),X:FnOnce(S)->u8,
    requires forall|s:&S| observe.requires((s,)),forall|s:&S| name.requires((s,)),
        forall|l:L| label.requires((l,)),forall|s:&S| pipeline.requires((s,)),forall|s:S| exit.requires((s,)),
    ensures match result {
        Err(e)=>code==e,
        Ok((s,watch,report))=>exit.ensures((s,),code) && (watch ==> observe.ensures((&s,),()))
            && (name.ensures((&s,),None::<L>) || exists|l:L| #[trigger] name.ensures((&s,),Some(l)) &&
                match report {SignalReport::Quiet=>true,SignalReport::Label=>label.ensures((l,),()),
                    SignalReport::Pipeline=>pipeline.ensures((&s,),())}),
    },
{
    let (status,watch,report)=match result {Err(code)=>return code,Ok(v)=>v};
    if watch {observe(&status);}
    if let Some(l)=name(&status) {
        match report {SignalReport::Quiet=>(),SignalReport::Label=>label(l),SignalReport::Pipeline=>pipeline(&status)}
    }
    exit(status)
}

pub fn native_action<S,M:FnOnce(S,bool)->u8,O:FnOnce(S),F:FnOnce(S,bool)->u8,B:FnOnce(S)->u8,
    T:FnOnce(S)->u8,L:FnOnce(S)->u8,C:FnOnce(S)->u8>(
    state:S,step:Step,metadata:M,offline:O,format:F,build:B,test:T,library:L,sources:C,
) -> (out:u8)
    requires forall|b:bool| metadata.requires((state,b)),offline.requires((state,)),
        forall|b:bool| format.requires((state,b)),build.requires((state,)),test.requires((state,)),
        library.requires((state,)),sources.requires((state,)),
    ensures match step {
        Step::MetadataProduct => metadata.ensures((state,false),out),
        Step::MetadataTests => metadata.ensures((state,true),out),
        Step::Offline => out == 0 && offline.ensures((state,),()),
        Step::FormatProduct => format.ensures((state,false),out),
        Step::FormatTests => format.ensures((state,true),out),
        Step::Build => build.ensures((state,),out),
        Step::Test => test.ensures((state,),out),
        Step::SelectLibrary => library.ensures((state,),out),
        Step::CheckSources => sources.ensures((state,),out),
    },
{
    match step {
        Step::MetadataProduct => metadata(state,false),
        Step::MetadataTests => metadata(state,true),
        Step::Offline => { offline(state); 0 },
        Step::FormatProduct => format(state,false),
        Step::FormatTests => format(state,true),
        Step::Build => build(state),
        Step::Test => test(state),
        Step::SelectLibrary => library(state),
        Step::CheckSources => sources(state),
    }
}

pub fn remember_program<T,F:FnOnce()->Option<T>>(proofs:bool,program:&mut T,lookup:F)
    requires lookup.requires(()),
    ensures if proofs { lookup.ensures((),Some(*final(program))) ||
        (lookup.ensures((),None) && *final(program)==*old(program)) } else { *final(program)==*old(program) },
{
    if proofs {
        if let Some(path)=lookup() { *program=path; }
    }
}

pub fn source_status<'a,F:FnOnce(&'a str)->u8>(status:u8,registration:Option<&'a str>,bootstrap:bool,
    default:&'a str,report:F) -> (out:u8)
    requires forall|m:&'a str| report.requires((m,)),
    ensures if status==0 { out==0 } else { match registration {
        Some(message) => report.ensures((message,),out),
        None => if bootstrap { out==status } else { report.ensures((default,),out) },
    }},
{
    if status==0 { return 0; }
    match registration {
        Some(message) => report(message),
        None => if bootstrap { status } else { report(default) },
    }
}

pub fn phase_action<S,M:FnOnce(S)->u8,P:FnOnce(S)->u8,N:FnOnce(S,Step)->u8,
    B:FnOnce(S)->u8,L:FnOnce(S)->u8,T:FnOnce(S)->u8,R:FnOnce(S)->u8>(
    state:S,step:checks::PhaseStep,mkdir:M,physical:P,native:N,build:B,links:L,test:T,receipts:R,
) -> (out:u8)
    requires mkdir.requires((state,)),physical.requires((state,)),forall|s:Step| native.requires((state,s)),
        build.requires((state,)),links.requires((state,)),test.requires((state,)),receipts.requires((state,)),
    ensures match step {
        checks::PhaseStep::Mkdir => mkdir.ensures((state,),out),
        checks::PhaseStep::Physical => physical.ensures((state,),out),
        checks::PhaseStep::Product => native.ensures((state,Step::FormatProduct),out),
        checks::PhaseStep::Tests => native.ensures((state,Step::FormatTests),out),
        checks::PhaseStep::Build => build.ensures((state,),out),
        checks::PhaseStep::Prepare => links.ensures((state,),out),
        checks::PhaseStep::Test => test.ensures((state,),out),
        checks::PhaseStep::Library => native.ensures((state,Step::SelectLibrary),out),
        checks::PhaseStep::Sources => native.ensures((state,Step::CheckSources),out),
        checks::PhaseStep::Receipts => receipts.ensures((state,),out),
    },
{
    match step {
        checks::PhaseStep::Mkdir => mkdir(state),
        checks::PhaseStep::Physical => physical(state),
        checks::PhaseStep::Product => native(state,Step::FormatProduct),
        checks::PhaseStep::Tests => native(state,Step::FormatTests),
        checks::PhaseStep::Build => build(state),
        checks::PhaseStep::Prepare => links(state),
        checks::PhaseStep::Test => test(state),
        checks::PhaseStep::Library => native(state,Step::SelectLibrary),
        checks::PhaseStep::Sources => native(state,Step::CheckSources),
        checks::PhaseStep::Receipts => receipts(state),
    }
}

pub fn link_observation<E,F:FnOnce(E)>(read:Result<Vec<u8>,E>,report:F) -> (out:Vec<u8>)
    requires forall|e:E| report.requires((e,)),
    ensures match read { Ok(bytes) => out@==bytes@, Err(e) => out.len()==0 && report.ensures((e,),()) },
{
    match read { Ok(bytes) => bytes, Err(e) => { report(e); Vec::new() } }
}

pub fn component_entry<T,F:FnOnce(bool)->T>(command:&[u8],run:F) -> (out:Option<T>)
    requires run.requires((true,)),run.requires((false,)),
    ensures if command@ == b"component-check-v1"@ {
        out.is_some() && run.ensures((false,),out.unwrap())
    } else if command@ == b"component-check-inner-v1"@ {
        out.is_some() && run.ensures((true,),out.unwrap())
    } else { out == None },
{
    if equal_bytes(command,b"component-check-v1") { Some(run(false)) }
    else if equal_bytes(command,b"component-check-inner-v1") { Some(run(true)) }
    else { None }
}

pub fn execute_plan<S,R,B,Reg,Native,Deps,Candidate,Proofs>(
    state:S, plan:NativePlan<R,B>, register:Reg, native:Native, dependencies:Deps, receipts:Candidate, proofs:Proofs,
) -> (out:u8)
    where Reg:FnOnce(S,R)->u8,Native:FnOnce(S,bool)->(S,u8),Deps:FnOnce(S,bool)->(S,u8),
        Candidate:FnOnce(S,B,u8)->u8,Proofs:FnOnce(S,u8)->u8,
    requires forall|r:R| register.requires((state,r)), forall|b:bool| native.requires((state,b)),
        forall|b:bool| dependencies.requires((state,b)),
        forall|s:S,b:B,c:u8| receipts.requires((s,b,c)), forall|s:S,c:u8| proofs.requires((s,c)),
    ensures match plan {
        NativePlan::Registration(r) => register.ensures((state,r),out),
        NativePlan::Candidate(b) => exists|p:(S,u8)| #[trigger] native.ensures((state,true),p)
            && receipts.ensures((p.0,b,p.1),out),
        NativePlan::Dependencies(each) => exists|p:(S,u8)| #[trigger] dependencies.ensures((state,each),p)
            && proofs.ensures((p.0,p.1),out),
        NativePlan::Direct(first) => exists|p:(S,u8)| #[trigger] native.ensures((state,first),p)
            && proofs.ensures((p.0,p.1),out),
    },
{
    match plan {
        NativePlan::Registration(r) => register(state,r),
        NativePlan::Candidate(b) => {
            let p=native(state,true);
            assert(native.ensures((state,true),p));
            receipts(p.0,b,p.1)
        },
        NativePlan::Dependencies(each) => {
            let p=dependencies(state,each);
            assert(dependencies.ensures((state,each),p));
            proofs(p.0,p.1)
        },
        NativePlan::Direct(first) => {
            let p=native(state,first);
            assert(native.ensures((state,first),p));
            proofs(p.0,p.1)
        },
    }
}

pub fn receipt_command<T,R:FnOnce(&'static str,T)->u8,C:FnOnce(&'static str,bool)->u8>(
    request:checks::Receipt<T>,run:R,collect:C,
) -> (out:Option<u8>)
    requires forall|t:T| run.requires(("run-compiler-proof",t)),
        forall|p:bool| collect.requires(("collect-compiler-proof",p)),
    ensures match request {
        checks::Receipt::Missing => out.is_none(),
        checks::Receipt::Run(t) => out.is_some() && run.ensures(("run-compiler-proof",t),out.unwrap()),
        checks::Receipt::Collect => out.is_some() && collect.ensures(("collect-compiler-proof",false),out.unwrap()),
        checks::Receipt::Project => out.is_some() && collect.ensures(("collect-compiler-proof",true),out.unwrap()),
    },
{
    match request {
        checks::Receipt::Missing => None,
        checks::Receipt::Run(t) => Some(run("run-compiler-proof",t)),
        checks::Receipt::Collect => Some(collect("collect-compiler-proof",false)),
        checks::Receipt::Project => Some(collect("collect-compiler-proof",true)),
    }
}

pub fn report_receipt<V:FnOnce(),C:FnOnce(),R:FnOnce()>(
    mode:checks::ProofMode,candidate:bool,code:u8,verifier:V,failed_candidate:C,required:R,
) -> (out:u8)
    requires verifier.requires(()),failed_candidate.requires(()),required.requires(()),
    ensures out == if mode is CandidateRun || code == 0 { code } else { 1u8 },
        mode is CacheRun && code != 0 ==> verifier.ensures((),()),
        mode is Collect && candidate && code != 0 ==> failed_candidate.ensures((),()),
        mode is Collect && !candidate && code != 0 ==> required.ensures((),()),
{
    let (status,diagnostic)=checks::proof_outcome(mode,candidate,code);
    match diagnostic {
        checks::Diagnostic::Quiet => (),
        checks::Diagnostic::Verifier => verifier(),
        checks::Diagnostic::Candidate => failed_candidate(),
        checks::Diagnostic::Required => required(),
    }
    status
}

pub fn collect_command<P,R:FnOnce(P)->u8,C:FnOnce(P)->u8>(project:bool,program:P,render:R,collect:C) -> (out:u8)
    requires render.requires((program,)),collect.requires((program,)),
    ensures if project { render.ensures((program,),out) } else { collect.ensures((program,),out) },
{
    if project { render(program) } else { collect(program) }
}

pub fn split_dispatch<U:FnOnce(),S:FnOnce(),M:FnOnce()->u8,O:FnOnce()->u8,E:FnOnce()->u8>(
    decision:checks::Dispatch,usage:U,invalid:S,missing:M,supervisor:O,execute:E,
) -> (out:u8)
    requires usage.requires(()),invalid.requires(()),missing.requires(()),supervisor.requires(()),execute.requires(()),
    ensures match decision {
        checks::Dispatch::Usage => out == 2 && usage.ensures((),()),
        checks::Dispatch::SplitUsage => out == 2 && invalid.ensures((),()),
        checks::Dispatch::MissingScratch => missing.ensures((),out),
        checks::Dispatch::Supervisor => supervisor.ensures((),out),
        checks::Dispatch::Execute => execute.ensures((),out),
    },
{
    match decision {
        checks::Dispatch::Usage => { usage(); 2 },
        checks::Dispatch::SplitUsage => { invalid(); 2 },
        checks::Dispatch::MissingScratch => missing(),
        checks::Dispatch::Supervisor => supervisor(),
        checks::Dispatch::Execute => execute(),
    }
}

pub fn component_recipe<T,E,F:FnOnce(&T)->bool>(mode:Mode, recipe:Result<T,E>, compatible:F)
    -> (out:Result<T,RecipeError<E>>)
    requires forall|v:&T| compatible.requires((v,)),
    ensures match recipe {
        Err(e) => out == if mode is Usage { Err(RecipeError::Usage) } else { Err(RecipeError::Decode(e)) },
        Ok(r) => (out == Ok(r) && compatible.ensures((&r,),true))
            || (out == Err(RecipeError::Incompatible) && compatible.ensures((&r,),false)),
    },
{
    match recipe {
        Err(e) => if matches!(mode,Mode::Usage) { Err(RecipeError::Usage) } else { Err(RecipeError::Decode(e)) },
        Ok(r) => if compatible(&r) { Ok(r) } else { Err(RecipeError::Incompatible) },
    }
}

#[derive(Debug,PartialEq,Eq)]
pub enum RecipeError<E> { Usage, Decode(E), Incompatible }

pub fn run_component<L:FnOnce()->u8,S:FnOnce()->u8,N:FnOnce()->u8,P:FnOnce()->u8,U:FnOnce()>(
    mode:Result<Mode,bool>, local:L,scratch:S,native:N,split:P,usage:U,
) -> (out:u8)
    requires local.requires(()),scratch.requires(()),native.requires(()),split.requires(()),usage.requires(()),
    ensures match mode {
        Ok(Mode::Local) => local.ensures((),out),
        Ok(Mode::Scratch) => scratch.ensures((),out),
        Ok(Mode::Native) => native.ensures((),out),
        Err(true) => split.ensures((),out),
        _ => out == 2 && usage.ensures((),()),
    },
{
    match mode {
        Ok(Mode::Local) => local(),
        Ok(Mode::Scratch) => scratch(),
        Ok(Mode::Native) => native(),
        Err(true) => split(),
        _ => { usage(); 2 }
    }
}

pub fn run_local<T,I:FnOnce(T)->u8,S:FnOnce()->u8,R:FnOnce()->u8>(
    step:LocalStep,bootstrap:Option<T>,install:I,shell:S,run:R,
) -> (out:u8)
    requires forall|t:T| install.requires((t,)), shell.requires(()), run.requires(()),
    ensures match step {
        LocalStep::Run => run.ensures((),out),
        LocalStep::Install => match bootstrap { Some(t) => install.ensures((t,),out), None => shell.ensures((),out) },
    },
{
    match local_action(step,bootstrap) {
        LocalAction::Managed(t) => install(t),
        LocalAction::Shell => shell(),
        LocalAction::Check => run(),
    }
}

pub fn install_with<T,H:FnOnce()->T,M:FnOnce()->T,F:FnOnce(),R:FnOnce(T)->u8>(
    source:super::managed_check::Installer,hosted:H,mise:M,missing:F,run:R,
) -> (out:u8)
    requires hosted.requires(()),mise.requires(()),missing.requires(()),forall|t:T| run.requires((t,)),
    ensures match source {
        super::managed_check::Installer::Missing => out == 1 && missing.ensures((),()),
        super::managed_check::Installer::Hosted => exists|t:T| #[trigger] hosted.ensures((),t) && run.ensures((t,),out),
        super::managed_check::Installer::Mise => exists|t:T| #[trigger] mise.ensures((),t) && run.ensures((t,),out),
    },
{
    match source {
        super::managed_check::Installer::Missing => { missing(); 1 },
        super::managed_check::Installer::Hosted => { let cmd=hosted(); assert(hosted.ensures((),cmd)); run(cmd) },
        super::managed_check::Installer::Mise => { let cmd=mise(); assert(mise.ensures((),cmd)); run(cmd) },
    }
}

pub fn choose_library<S,T,C:FnOnce(S,T)->u8,N:FnOnce(S)->u8>(state:S,bootstrap:Option<T>,candidate:C,normal:N)
    -> (out:u8)
    requires forall|t:T| candidate.requires((state,t)),normal.requires((state,)),
    ensures match bootstrap { Some(plan) => candidate.ensures((state,plan),out), None => normal.ensures((state,),out) },
{
    match bootstrap { Some(plan) => candidate(state,plan), None => normal(state) }
}

pub fn save_library<T,F:FnOnce(T),E:FnOnce()->u8>(path:Option<T>,store:F,missing:E) -> (out:u8)
    requires forall|p:T| store.requires((p,)), missing.requires(()),
    ensures match path {
        Some(p) => out == 0 && store.ensures((p,),()),
        None => missing.ensures((),out),
    },
{
    match path { Some(p) => { store(p); 0 }, None => missing() }
}

/// The selected program is retained even if its library query failed.
pub fn save_candidate<T,U>(pair:Result<(T,Result<U,u8>),u8>,program:&mut T,library:&mut U) -> (out:u8)
    ensures match pair {
        Err(code) => out == code && *final(program) == *old(program) && *final(library) == *old(library),
        Ok((p,r)) => *final(program) == p && match r {
            Err(code) => out == code && *final(library) == *old(library),
            Ok(lib) => out == 0 && *final(library) == lib,
        },
    },
{
    let (p,result)=match pair { Ok(pair) => pair, Err(code) => return code };
    *program=p;
    match result { Err(code) => code, Ok(lib) => { *library=lib; 0 } }
}

pub fn render_token(output:&mut Vec<u8>,token:&[u8],name:&[u8],line:&[u8]) -> (used:usize)
    requires token.len()>0,
    ensures ({
        let before=old(output)@;
        let field=token@;
        if field==seq![b'%',b's'] || field==seq![b'%',b'1',b'$',b's'] {
            used==token.len() && final(output)@==before+name@
        } else if field==seq![b'%',b'd'] || field==seq![b'%',b'2',b'$',b'd'] {
            used==token.len() && final(output)@==before+line@
        } else {
            used==1 || (field==seq![b'%',b'%'] && used==2)
        }
    }),
    token@==seq![b'%',b'%'] ==> used==2 && final(output)@==old(output)@.push(37),
    used==1 ==> final(output)@==old(output)@.push(token@[0]),
{
    match diagnostic_field(token) {
        Field::Name=>output.extend_from_slice(name),
        Field::Line=>output.extend_from_slice(line),
        Field::Percent=>output.push(b'%'),
        Field::Literal=>{output.push(token[0]);return 1;},
    }
    token.len()
}

pub fn consumer_check<F:FnOnce()->u8,G:FnOnce()->u8>(test:u8,tee:u8,separate:bool,runner:F,search:G)
    -> (out:u8)
    requires runner.requires(()),search.requires(()),
    ensures if tee!=0 {out==tee} else if test!=0 {out==test}
        else if separate {runner.ensures((),out)} else {search.ensures((),out)},
{
    let status=pipeline_exit(test,tee);
    if status!=0 {return status;}
    if separate {runner()} else {search()}
}

pub fn cleanup_guard<T,R:FnOnce(T,u8)->u8,D:FnOnce(T)->u8>(guard:T,signal:i32,retain:R,remove:D) -> (out:u8)
    requires forall|s:u8| retain.requires((guard,s)), remove.requires((guard,)),
    ensures if signal==0 {remove.ensures((guard,),out)}
        else {exists|s:u8| s!=0 && #[trigger] retain.ensures((guard,s),out)
            && (1<=signal<=127 ==> s as int==128+signal as int)},
{
    if signal!=0 {
        let status=stop_after_wait(0,signal);
        let result=retain(guard,status);
        assert(retain.ensures((guard,status),result));
        return result;
    }
    remove(guard)
}

pub fn protect_directory<T,E,F:FnOnce(E)->u8>(slot:&mut Option<T>,claim:Result<T,E>,report:F) -> (out:u8)
    requires forall|e:E| report.requires((e,)),
    ensures match claim {
        Ok(t)=>*final(slot)==Some(t) && out==0,
        Err(e)=>*final(slot)==*old(slot) && report.ensures((e,),out),
    },
{
    match claim {Ok(guard)=>{*slot=Some(guard);0},Err(e)=>report(e)}
}

pub fn dispatch_mode(selected:Mode,temporary:bool,separate:bool,inner:bool,arguments:usize,split:bool)
    -> (out:Result<Mode,bool>)
    ensures out==if !inner && arguments>0 && split {Err(true)}
        else if inner {if separate && !temporary && selected is Native {Ok(selected)} else {Err(false)}}
        else if selected is Usage || ((temporary || separate) && selected is Native) {Err(false)}
        else {Ok(selected)},
{
    if !inner && arguments>0 && split {return Err(true);}
    if !accepts_mode(selected,temporary,separate,inner) {return Err(false);}
    Ok(selected)
}


pub fn valid_packages<F:Fn(usize)->bool>(count:Option<usize>,validate:F) -> (ok:bool)
    requires forall|i:usize| count.is_some() && i<count.unwrap() ==> validate.requires((i,)),
    ensures ok ==> count.is_some() && forall|j:usize| j<count.unwrap() ==> validate.ensures((j,),true),
        !ok && count.is_some() ==> exists|i:usize| i<count.unwrap() && #[trigger] validate.ensures((i,),false)
            && forall|j:usize| j<i ==> validate.ensures((j,),true),
{
    let Some(n)=count else {return false;};
    let mut i=0;
    while i<n
        invariant count==Some(n), i<=n, forall|j:usize| j<n ==> validate.requires((j,)),
            forall|j:usize| j<i ==> validate.ensures((j,),true),
        decreases n-i,
    {
        if !validate(i) { return false; }
        i+=1;
    }
    true
}

pub fn metadata_status<F:FnOnce()->Result<bool,u8>>(status:u8,inspect:F) -> (out:Result<bool,u8>)
    requires inspect.requires(()),
    ensures status!=0 ==> out==Err(status), status==0 ==> inspect.ensures((),out),
{
    if status!=0 { return Err(status); }
    inspect()
}

pub fn selection_output<T>(result:Result<(bool,T),u8>) -> (out:Option<T>)
    ensures out==match result { Ok((true,t))=>Some(t),_=>None },
{
    match result { Ok((true,t))=>Some(t),_=>None }
}

pub fn signal_if_empty(signal:i32,interrupt:i32) -> (only_empty:bool)
    ensures only_empty == (signal==interrupt),
{ signal==interrupt }

pub fn install_signal<T,E,F:FnOnce()->Result<T,E>>(ignored:bool,set:F) -> (out:Result<Option<T>,E>)
    requires set.requires(()),
    ensures match out {
        Ok(None)=>ignored,
        Ok(Some(saved))=>!ignored && set.ensures((),Ok::<T,E>(saved)),
        Err(e)=>!ignored && set.ensures((),Err::<T,E>(e)),
    },
{
    if ignored { return Ok(None); }
    Ok(Some(set()?))
}

#[derive(Debug,PartialEq,Eq)]
pub enum PipelineMember<T> { Signal(T),Done,Exit(u8) }

pub fn member<T>(signal:Option<T>,success:bool,code:u8) -> (out:PipelineMember<T>)
    ensures out == match signal { Some(s)=>PipelineMember::Signal(s),
        None=>if success {PipelineMember::Done} else {PipelineMember::Exit(code)} },
{
    if let Some(s)=signal { return PipelineMember::Signal(s); }
    if success { PipelineMember::Done } else { PipelineMember::Exit(code) }
}

pub fn before_effect<F:FnOnce()->u8>(pending:i32,effect:F) -> (code:u8)
    requires effect.requires(()),
    ensures pending==0 ==> effect.ensures((),code),
        pending!=0 ==> code!=0, 1<=pending<=127 ==> code as int==128+pending as int,
{
    if pending!=0 { return stop_after_wait(0,pending); }
    effect()
}

#[derive(Debug,PartialEq,Eq)]
pub enum NativePlan<R,B> { Registration(R), Candidate(B), Dependencies(bool), Direct(bool) }

pub fn native_plan<R,B>(registration:Option<R>,bootstrap:Option<B>,each:Option<bool>,
    consumers:bool,temporary:bool,inner:bool) -> (plan:NativePlan<R,B>)
    ensures plan == match registration {
        Some(r)=>NativePlan::Registration(r),
        None=>match bootstrap {
            Some(b)=>NativePlan::Candidate(b),
            None=>match each {
                Some(format)=>NativePlan::Dependencies(format),
                None=>NativePlan::Direct(consumers || temporary || inner),
            }
        }
    },
{
    if let Some(r)=registration { return NativePlan::Registration(r); }
    if let Some(b)=bootstrap { return NativePlan::Candidate(b); }
    if let Some(format)=each { return NativePlan::Dependencies(format); }
    NativePlan::Direct(consumers || temporary || inner)
}

pub fn separate(each:Option<bool>) -> (yes:bool)
    ensures yes == (each==Some(true)),
{ matches!(each,Some(true)) }

pub fn child_options(separate:bool, offline:bool, configured:bool, active:bool) -> (flags:(bool,bool,bool))
    ensures flags.0 == !separate, flags.1 == offline, flags.2 == (configured && active),
{
    (!separate,offline,configured && active)
}

pub fn build_output<T>(binary:Option<T>,separate:bool) -> (out:(&'static str,Option<T>,Option<&'static str>))
    ensures out.0@ == (if binary.is_some() { "cargo.jsonl"@ } else { "build.jsonl"@ }),
        out.1==binary, out.2==if separate {Some("product")} else {None},
{
    (if binary.is_some() {"cargo.jsonl"} else {"build.jsonl"},binary,if separate {Some("product")} else {None})
}

pub fn capture_result<T>(success:bool,status:u8,output:T) -> (out:Result<T,u8>)
    ensures out==if success { Ok(output) } else { Err(status) },
{
    if success {Ok(output)} else {Err(status)}
}

pub fn candidate_pair<T,U,F:FnOnce(&T)->Result<U,u8>>(select:Result<T,u8>,library:F)
    -> (out:Result<(T,Result<U,u8>),u8>)
    requires forall|t:&T| library.requires((t,)),
    ensures match select {
        Err(e)=>out==Err(e),
        Ok(program)=>out.is_ok() && out->Ok_0.0==program && library.ensures((&program,),out->Ok_0.1),
    },
{
    let program=select?;
    let result=library(&program);
    Ok((program,result))
}

#[derive(Debug,PartialEq,Eq)]
pub enum LocalAction<T>{ Managed(T),Shell,Check }

pub fn local_action<T>(step:LocalStep,bootstrap:Option<T>) -> (out:LocalAction<T>)
    ensures out==match step {
        LocalStep::Run=>LocalAction::Check,
        LocalStep::Install=>match bootstrap {Some(b)=>LocalAction::Managed(b),None=>LocalAction::Shell},
    },
{
    match step {
        LocalStep::Run=>LocalAction::Check,
        LocalStep::Install=>match bootstrap {Some(b)=>LocalAction::Managed(b),None=>LocalAction::Shell},
    }
}


#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegistrationStep {
    Fixture, Product, Tests, Closure, Build, FindGit, Mkdir, Git, Cli, Test, Library, Sources,
}

/// execute stops on the first nonzero observation, before building or publishing test tools.
pub fn registration_steps() -> (steps:[RegistrationStep;12])
    ensures steps[0] is Fixture, steps[1] is Product, steps[2] is Tests,
        steps[3] is Closure, steps[4] is Build, steps[5] is FindGit,
        steps[6] is Mkdir, steps[7] is Git, steps[8] is Cli, steps[9] is Test,
        steps[10] is Library, steps[11] is Sources,
{
    use self::RegistrationStep::*;
    [Fixture, Product, Tests, Closure, Build, FindGit, Mkdir, Git, Cli, Test, Library, Sources]
}

#[derive(Debug,PartialEq,Eq)]
pub enum ClosureError<E> { Exit(u8), Write(E), Missing, Invalid(String) }

/// On command or pipe failure retain the original diagnostic stream for closure_reply,
/// never attempt to acquire additional files on behalf of a failed operation.
pub fn closure_bytes<F:FnOnce(Vec<u8>)->Result<Vec<u8>,String>>(
    metadata:u8,graph:u8,written:bool,stdout:Vec<u8>,finish:F
) -> (result:Result<Vec<u8>,String>)
    requires metadata==0 && graph==0 && written ==> finish.requires((stdout,)),
    ensures if metadata==0 && graph==0 && written {finish.ensures((stdout,),result)}
        else {result==Ok::<Vec<u8>,String>(stdout)},
{
    if metadata==0 && graph==0 && written { finish(stdout) } else { Ok(stdout) }
}

pub fn closure_reply<E,F:FnOnce()->Option<String>>(
    metadata:u8, graph:u8, write:Result<(),E>, bytes:usize, assess:F,
) -> (out:Result<(),ClosureError<E>>)
    requires assess.requires(()),
    ensures match out {
        Ok(()) => metadata==0 && graph==0 && write.is_ok() && bytes>0 &&
            assess.ensures((),None::<String>),
        Err(ClosureError::Invalid(message)) => bytes>0 && assess.ensures((),Some(message)),
        Err(ClosureError::Exit(code)) => code!=0 && code == (if graph!=0 {graph} else {metadata}),
        Err(ClosureError::Write(e)) => metadata==0 && graph==0 && write==Err(e),
        Err(ClosureError::Missing) => metadata==0 && graph==0 && write.is_ok() && bytes==0,
    },
{
    if bytes>0 {
        if let Some(e)=assess() { return Err(ClosureError::Invalid(e)); }
    }
    let status=pipeline_exit(metadata,graph);
    if status!=0 { return Err(ClosureError::Exit(status)); }
    if let Err(e)=write { return Err(ClosureError::Write(e)); }
    if bytes==0 { return Err(ClosureError::Missing); }
    Ok(())
}

pub fn metadata_input<T,F:FnOnce()->Result<T,String>>(status:u8,bytes:usize,decode:F)
    -> (out:Result<T,ClosureError<()>>)
    requires decode.requires(()),
    ensures match out {
        Ok(request)=>bytes>0 && decode.ensures((),Ok::<T,String>(request)),
        Err(ClosureError::Exit(code))=>bytes==0 && status!=0 && code==status,
        Err(ClosureError::Invalid(message))=>bytes>0 && decode.ensures((),Err::<T,String>(message)),
        Err(ClosureError::Missing)=>bytes==0 && status==0,
        Err(ClosureError::Write(_))=>false,
    },
{
    if bytes==0 {
        return Err(if status==0 {ClosureError::Missing} else {ClosureError::Exit(status)});
    }
    match decode() { Ok(request)=>Ok(request),Err(e)=>Err(ClosureError::Invalid(e)) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode { Local, Scratch, Native, Usage }

pub fn mode(count: usize, first: &[u8]) -> (out: Mode)
    ensures
        (out is Local) == (count == 0),
        (out is Scratch) == (count == 1 && first@ == b"--native"@),
        (out is Native) == (count == 1 && first@ == b"--native-in-directory"@),
        (out is Usage) == (count > 1 || (count == 1
            && first@ != b"--native"@ && first@ != b"--native-in-directory"@)),
{
    assert(b"--native"@.len() == 8);
    assert(b"--native-in-directory"@.len() == 21);
    if count == 0 { Mode::Local }
    else if count != 1 { Mode::Usage }
    else if equal_bytes(first, b"--native") { Mode::Scratch }
    else if equal_bytes(first, b"--native-in-directory") { Mode::Native }
    else { Mode::Usage }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalStep { Install, Run }

pub fn local_steps() -> (steps: [LocalStep; 2])
    ensures steps[0] is Install, steps[1] is Run,
{ [LocalStep::Install, LocalStep::Run] }

/// Executable lookup and direct paths have different diagnostics on Bash 3.
pub fn launch_failure(missing: bool, searched: bool) -> (result: (u8,bool))
    ensures result.0 == if missing { 127u8 } else { 126u8 },
        result.1 == (missing && searched),
{
    (failed_exec_code(false,missing,searched), missing && searched)
}

pub fn waited<S,E,W: FnOnce(S) -> Result<(u32,E),u8>>(spawn: Result<S,u8>, wait: W)
    -> (out: Result<(u32,E),u8>)
    requires forall|s:S| wait.requires((s,)),
    ensures match spawn {
        Err(code) => out == Err(code),
        Ok(child) => wait.ensures((child,),out),
    },
{
    wait(spawn?)
}

pub fn child_code(result: Result<(Option<i32>,Option<i32>),u8>) -> (status: u8)
    ensures match result {
        Err(failure) => status == failure,
        Ok((Some(code),_)) => status as int == if 0 <= code <= 255 { code as int } else { 1int },
        Ok((None,Some(signal))) => status as int == if 1 <= signal <= 127 { 128 + signal as int } else { 1int },
        Ok((None,None)) => status == 1,
    },
{
    match result {
        Err(code) => code,
        Ok((code,signal)) => super::native_policy::shell_exit(code,signal),
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum SignalReport { Quiet, Pipeline, Label }

pub fn foreground<S>(wait: Result<S,u8>, bash3: Option<bool>, direct: bool, cleanup: bool)
    -> (out: Result<(S,bool,SignalReport),u8>)
    ensures match wait {
        Err(code) => out == Err(if code == 127 && bash3 == Some(true) && direct { 1u8 } else { code }),
        Ok(status) => out.is_ok() && out->Ok_0.0 == status
            && out->Ok_0.1 == (bash3.is_some() && !cleanup)
            && out->Ok_0.2 == match bash3 {
                None => SignalReport::Quiet, Some(true) => SignalReport::Pipeline, Some(false) => SignalReport::Label,
            },
    },
{
    match wait {
        Err(127) if matches!(bash3,Some(true)) && direct => Err(failed_exec_code(true,true,false)),
        Err(code) => Err(code),
        Ok(status) => Ok((status, bash3.is_some() && !cleanup, match bash3 {
            None => SignalReport::Quiet,
            Some(true) => SignalReport::Pipeline,
            Some(false) => SignalReport::Label,
        })),
    }
}

pub fn signal_label(signal: i32, term: i32, hup: i32, kill: i32) -> (name: Option<&'static str>)
    ensures name == if signal == term { Some("Terminated") }
        else if signal == hup { Some("Hangup") }
        else if signal == kill { Some("Killed") } else { None },
{
    if signal == term { Some("Terminated") }
    else if signal == hup { Some("Hangup") }
    else if signal == kill { Some("Killed") }
    else { None }
}

pub fn failed_exec_code(legacy: bool, missing: bool, searched: bool) -> (status: u8)
    ensures status == (if missing && searched { 127u8 }
        else if legacy { 1u8 } else if missing { 127u8 } else { 126u8 }),
{
    if missing && searched { 127 } else if legacy { 1 } else if missing { 127 } else { 126 }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field { Name, Line, Percent, Literal }

// Only the string and integer positions from Bash's two gettext formats are substituted.
pub fn diagnostic_field(token: &[u8]) -> (field: Field)
    ensures
        (field is Name) == (token@ == seq![b'%', b's'] || token@ == seq![b'%', b'1', b'$', b's']),
        (field is Line) == (token@ == seq![b'%', b'd'] || token@ == seq![b'%', b'2', b'$', b'd']),
        (field is Percent) == (token@ == seq![b'%', b'%']),
        (field is Literal) == (!(field is Name) && !(field is Line) && !(field is Percent)),
{
    if equal_bytes(token, &[b'%', b's']) || equal_bytes(token, &[b'%', b'1', b'$', b's']) { Field::Name }
    else if equal_bytes(token, &[b'%', b'd']) || equal_bytes(token, &[b'%', b'2', b'$', b'd']) { Field::Line }
    else if equal_bytes(token, &[b'%', b'%']) { Field::Percent }
    else { Field::Literal }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step { MetadataProduct, MetadataTests, Offline, FormatProduct, FormatTests,
    Build, Test, SelectLibrary, CheckSources }

pub fn dependency_steps(each: bool) -> (steps: [Step; 9])
    ensures steps[0] is MetadataProduct,
        each ==> (steps[1] is FormatProduct && steps[2] is MetadataTests
            && steps[3] is FormatTests && steps[4] is Offline),
        !each ==> (steps[1] is MetadataTests && steps[2] is Offline
            && steps[3] is FormatProduct && steps[4] is FormatTests),
        steps[5] is Build, steps[6] is Test, steps[7] is SelectLibrary, steps[8] is CheckSources,
{
    use self::Step::*;
    if each {
        [MetadataProduct, FormatProduct, MetadataTests, FormatTests, Offline,
            Build, Test, SelectLibrary, CheckSources]
    } else {
        [MetadataProduct, MetadataTests, Offline, FormatProduct, FormatTests,
            Build, Test, SelectLibrary, CheckSources]
    }
}

pub fn local_manifest(path: &[u8], product: &[u8], tests: &[u8], each: bool, testing: bool)
    -> (accepted: bool)
    ensures accepted == (path@ == product@ || ((!each || testing) && path@ == tests@)),
{
    equal_bytes(path, product) || ((!each || testing) && equal_bytes(path, tests))
}

pub open spec fn matches_source(s: Seq<u8>, at: int, prefix: Seq<u8>, boundary: bool) -> bool {
    let end = at + prefix.len();
    &&& 0 <= at && end <= s.len()
    &&& forall|j:int| 0 <= j < prefix.len() ==> #[trigger] s[at+j] == prefix[j]
    &&& !boundary || end == s.len() || s[end] == b'.' || s[end] == b'/'
        || s[end] == b'?' || s[end] == b'#'
}

fn matches_at(s: &[u8], at: usize, prefix: &[u8], boundary: bool) -> (found: bool)
    requires at <= s.len(),
    ensures found == matches_source(s@, at as int, prefix@, boundary),
{
    if prefix.len() > s.len() - at { return false; }
    let mut i = 0;
    while i < prefix.len()
        invariant
            i <= prefix.len(), at + prefix.len() <= s.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] s@[at+j] == prefix@[j],
        decreases prefix.len()-i,
    {
        if s[at+i] != prefix[i] { return false; }
        i += 1;
    }
    let end = at+i;
    !boundary || end == s.len() || matches!(s[end], b'.' | b'/' | b'?' | b'#')
}

pub open spec fn excluded(s: Seq<u8>, at: int) -> bool {
    matches_source(s, at, b"github.com/chrono-harness/"@, false)
    || matches_source(s, at, b"github.com:chrono-harness/"@, false)
    || matches_source(s, at, b"github.com/chronoaiproject/chrono-harness"@, true)
    || matches_source(s, at, b"github.com:chronoaiproject/chrono-harness"@, true)
}

// JSON decoding and case folding belong to the caller. Scheme names are case sensitive.
pub fn remote_source(raw: &[u8], folded: &[u8]) -> (ok: bool)
    ensures ok == (matches_source(raw@, 0, b"registry+"@, false)
        || (matches_source(raw@, 0, b"git+"@, false)
            && forall|i:int| 0 <= i < folded.len() ==> !#[trigger] excluded(folded@, i))),
{
    if matches_at(raw, 0, b"registry+", false) { return true; }
    if !matches_at(raw, 0, b"git+", false) { return false; }
    let mut i = 0;
    while i < folded.len()
        invariant i <= folded.len(),
            !matches_source(raw@, 0, b"registry+"@, false),
            matches_source(raw@, 0, b"git+"@, false),
            forall|j:int| 0 <= j < i ==> !#[trigger] excluded(folded@, j),
        decreases folded.len()-i,
    {
        if matches_at(folded, i, b"github.com/chrono-harness/", false)
            || matches_at(folded, i, b"github.com:chrono-harness/", false)
            || matches_at(folded, i, b"github.com/chronoaiproject/chrono-harness", true)
            || matches_at(folded, i, b"github.com:chronoaiproject/chrono-harness", true)
        {
            assert(excluded(folded@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn proof_pass(before: Seq<(usize,u8)>, trace: Seq<(usize,u8)>, native: u8, count: usize, status: u8) -> bool {
    let start = before.len() as int;
    let n = trace.len() - start;
    &&& trace.take(start) == before
    &&& if native != 0 {
        n == 0 && status == native
    } else {
        &&& 0 <= n <= count
        &&& if status == 0 { n == count } else { n > 0 && trace.last().1 == status }
        &&& forall|i:int| 0 <= i < n ==> (
            #[trigger] trace[start+i].0 == i
            && trace[start+i].1 == if i == n-1 { status } else { 0u8 })
    }
}

/// The second trace is empty on any failure before collection.
pub fn run_then_collect<T: super::hosted_setup::Operations<usize>>(
    native: u8, count: usize, run: &mut T, collect: &mut T,
) -> (status: u8)
    ensures exists|first:u8|
        #[trigger] proof_pass(old(run).observations(),final(run).observations(),native,count,first)
        && proof_pass(old(collect).observations(),final(collect).observations(),first,count,status),
        native != 0 ==> status == native && final(collect).observations() == old(collect).observations(),
        status == 0 ==> native == 0
            && final(run).observations().len() == old(run).observations().len() + count
            && final(collect).observations().len() == old(collect).observations().len() + count,
{
    let first = check_proofs(native,count,run);
    let result = check_proofs(first,count,collect);
    proof {
        if first != 0 {
            assert(collect.observations() =~= old(collect).observations());
        }
    }
    result
}

/// The native library must match before any proof is examined. execute()
/// proves the exact successful prefix and propagates the first failing exit.
pub fn check_proofs<T: super::hosted_setup::Operations<usize>>(
    native: u8, count: usize, ops: &mut T,
) -> (status: u8)
    ensures proof_pass(old(ops).observations(), final(ops).observations(), native, count, status),
{
    if native != 0 {
        proof { assert(ops.observations().take(ops.observations().len() as int) =~= ops.observations()); }
        return native;
    }
    let mut indices: Vec<usize> = Vec::new();
    while indices.len() < count
        invariant indices.len() <= count,
            forall|i:int| 0 <= i < indices.len() ==> #[trigger] indices@[i] == i,
        decreases count-indices.len(),
    {
        indices.push(indices.len());
    }
    let ghost start = ops.observations().len() as int;
    let result = super::hosted_setup::execute(indices.as_slice(), ops);
    proof {
        let trace = ops.observations();
        let n = trace.len() - start;
        assert forall|i:int| 0 <= i < n implies (
            #[trigger] trace[start+i].0 == i
            && trace[start+i].1 == if i == n-1 { result } else { 0u8 }) by {
            assert(indices@[i] == i);
            if result != 0 && i == n-1 {
                assert(trace[start+i] == trace.last());
            } else {
                assert(trace[start+i] == (indices@[i], 0u8));
            }
        }
    }
    result
}

pub fn native_steps(build_first: bool) -> (steps: [Step; 6])
    ensures steps[0] is FormatProduct,
        build_first ==> (steps[1] is Build && steps[2] is FormatTests),
        !build_first ==> (steps[1] is FormatTests && steps[2] is Build),
        steps[3] is Test, steps[4] is SelectLibrary, steps[5] is CheckSources,
{
    use self::Step::*;
    if build_first {
        [FormatProduct, Build, FormatTests, Test, SelectLibrary, CheckSources]
    } else {
        [FormatProduct, FormatTests, Build, Test, SelectLibrary, CheckSources]
    }
}

pub fn accepts_mode(selected: Mode, temporary: bool, separate: bool, inner: bool) -> (ok: bool)
    ensures ok == if inner { separate && !temporary && selected is Native }
        else { !(selected is Usage) && !((temporary || separate) && selected is Native) },
{
    if inner {
        return separate && !temporary && matches!(selected, Mode::Native);
    }
    match selected {
        Mode::Usage => false,
        Mode::Native => !temporary && !separate,
        _ => true,
    }
}

#[derive(Clone, Copy, Debug)]
pub enum DirectoryStep { Create, Check, Remove, Retain(u8) }

#[derive(Clone, Copy)]
pub enum FixtureStep { Find, Directory, Link, Runner }

pub fn fixture_steps() -> (steps: [FixtureStep;4])
    ensures steps[0] is Find, steps[1] is Directory, steps[2] is Link, steps[3] is Runner,
{
    use self::FixtureStep::*;
    [Find, Directory, Link, Runner]
}

pub fn command_diagnostic<L: FnOnce(u8), D: FnOnce(u8)>(
    legacy: bool, missing: bool, searched: bool, lookup: L, detail: D,
) -> (code: u8)
    requires forall|s:u8| lookup.requires((s,)), forall|s:u8| detail.requires((s,)),
    ensures code == (if missing && searched { 127u8 } else if legacy { 1u8 }
        else if missing { 127u8 } else { 126u8 }),
        if missing && searched { lookup.ensures((code,),()) } else { detail.ensures((code,),()) },
{
    let (normal, named) = launch_failure(missing, searched);
    let status = if legacy { failed_exec_code(true,missing,searched) } else { normal };
    if named { lookup(status); } else { detail(status); }
    status
}

pub fn report_proof<'a, F: FnOnce(&'a str)>(code: u8, failure: Option<&'a str>, emit: F)
    -> (status: u8)
    requires forall|msg:&'a str| emit.requires((msg,)),
    ensures if code != 0 && failure.is_some() {
        status == 1 && emit.ensures((failure->Some_0,),())
    } else { status == code },
{
    if code != 0 {
        if let Some(message) = failure { emit(message); }
    }
    proof_exit(code, failure.is_some())
}

pub fn export_binary<F: FnOnce(), C: FnOnce(&'static str)>(
    selected: bool, accessible: bool, export: F, coverage: C,
) -> (status: u8)
    requires export.requires(()), forall|msg:&'static str| coverage.requires((msg,)),
    ensures status == (if selected && accessible { 0u8 } else { 1u8 }),
        if !selected { coverage.ensures(("native release entry was not identified",),()) }
        else if !accessible { coverage.ensures(("native release executable is missing",),()) }
        else { export.ensures((),()) },
{
    match binary_selection(selected, accessible) {
        BinarySelection::Missing => coverage("native release entry was not identified"),
        BinarySelection::Inaccessible => coverage("native release executable is missing"),
        BinarySelection::Ready => { export(); return 0; }
    }
    1
}

pub enum BinarySelection { Missing, Inaccessible, Ready }

pub fn proof_exit(code: u8, report_coverage: bool) -> (status: u8)
    ensures
        (status == 0) == (code == 0),
        !report_coverage ==> status == code,
        report_coverage && code != 0 ==> status == 1,
{
    if report_coverage && code != 0 { 1 } else { code }
}

pub fn binary_selection(selected: bool, executable: bool) -> (decision: BinarySelection)
    ensures
        (decision is Missing) == !selected,
        (decision is Inaccessible) == (selected && !executable),
        (decision is Ready) == (selected && executable),
{
    if !selected { BinarySelection::Missing }
    else if !executable { BinarySelection::Inaccessible }
    else { BinarySelection::Ready }
}

/// Bash ignores an interrupt delivered only to itself while waiting for a
/// foreground command. A terminating signal remains pending through cleanup.
pub fn pending_after_wait(parent: i32, child: Option<i32>) -> (signal: i32)
    ensures
        parent != 2 ==> signal == parent,
        parent == 2 && child == Some(2i32) ==> signal == 2,
        parent == 2 && child != Some(2i32) ==> signal == 0,
{
    if parent == 2 && !matches!(child, Some(2)) { 0 } else { parent }
}

pub fn stop_after_wait(status: u8, pending: i32) -> (code: u8)
    ensures
        pending == 0 ==> code == status,
        pending != 0 ==> code != 0,
        1 <= pending <= 127 ==> code as int == 128 + pending as int,
{
    if pending == 0 { status }
    else { super::native_policy::shell_exit(None, Some(pending)) }
}

pub fn trap_line(legacy: bool, end_line: usize) -> (line: usize)
    ensures line == (if legacy { end_line } else { 1usize }),
{
    if legacy { end_line } else { 1 }
}

pub fn in_temporary_directory<T: super::hosted_setup::Operations<DirectoryStep>>(ops: &mut T) -> (status: u8)
    ensures ({
        let start = old(ops).observations().len() as int;
        let trace = final(ops).observations();
        &&& trace.take(start) == old(ops).observations()
        &&& trace.len() > start
        &&& trace[start].0 is Create
        &&& if trace[start].1 != 0 {
            trace.len() == start + 1 && status == trace[start].1
        } else {
            &&& trace.len() == start + 3
            &&& trace[start + 1].0 is Check
            &&& if trace[start + 1].1 == 0 { trace[start + 2].0 is Remove }
                else { trace[start + 2].0 == DirectoryStep::Retain(trace[start + 1].1) }
            &&& status == (if trace[start + 1].1 == 0 { trace[start + 2].1 }
                            else { trace[start + 1].1 })
        }
    }),
{
    let create = ops.apply(DirectoryStep::Create);
    if create != 0 { return create; }
    let check = ops.apply(DirectoryStep::Check);
    if check != 0 {
        ops.apply(DirectoryStep::Retain(check));
        return check;
    }
    ops.apply(DirectoryStep::Remove)
}

pub fn pipeline_exit(test: u8, tee: u8) -> (out: u8)
    ensures
        (out == 0) == (test == 0 && tee == 0),
        tee != 0 ==> out == tee,
        tee == 0 ==> out == test,
{
    if tee == 0 { test } else { tee }
}

pub fn consumer_exit(grep: u8) -> (out: u8)
    ensures (out == 0) == (grep == 0), grep != 0 ==> out == 1,
{
    if grep == 0 { 0 } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
pub mod command {
    use super::{LocalStep, Mode, Step, local_steps, mode, native_steps};
    use crate::native_scratch::ComponentScratch;
    use crate::verified_bindings::managed_check::recipe::Managed;
    use crate::verified_bindings::{
        hosted_setup::{Operations, execute},
        native_policy::shell_exit,
    };
    use serde::Deserialize;
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs::{self, File},
        io,
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            process::{CommandExt, ExitStatusExt},
        },
        path::{Path, PathBuf},
        process::{Command, ExitStatus, Stdio},
        sync::atomic::{AtomicI32, Ordering},
    };

    // This single-threaded CLI owns the dispositions only for the duration
    // of --native. Never run cleanup, allocate or print inside the handler.
    static PENDING: AtomicI32 = AtomicI32::new(0);

    // verus-boundary 5b144c0020dc9a7e2ec9ce64e2d8fb13101fd57d69e535745366b3c6cff18996 Supply atomic compare_exchange and store to remember_signal in the Unix handler.
    extern "C" fn remember(signal: i32) {
        super::remember_signal(
            signal,
            libc::SIGINT,
            |old, next| {
                let _ = PENDING.compare_exchange(old, next, Ordering::Relaxed, Ordering::Relaxed);
            },
            |next| PENDING.store(next, Ordering::Relaxed),
        );
    }

    struct Signals(Vec<(i32, libc::sigaction)>);

    impl Signals {
        // verus-boundary 2811fdf61a493217fa4dc8e2819e2f0f38f65af2e10df62884b94d66056c47c7 Supply sigaction calls, previous dispositions and errno to signal_result, install_signal and save_handler.
        fn install() -> io::Result<Self> {
            let mut saved = Self(Vec::new());
            for signal in [libc::SIGHUP, libc::SIGINT, libc::SIGTERM] {
                // SAFETY: sigaction writes the previous disposition into old.
                // Use a new empty mask, leaving inherited ignores unchanged.
                unsafe {
                    let mut old = std::mem::zeroed::<libc::sigaction>();
                    super::signal_result(
                        libc::sigaction(signal, std::ptr::null(), &mut old),
                        io::Error::last_os_error,
                    )?;
                    let installed: io::Result<_> =
                        super::install_signal(old.sa_sigaction == libc::SIG_IGN, || {
                            let mut handler = std::mem::zeroed::<libc::sigaction>();
                            handler.sa_sigaction = remember as *const () as libc::sighandler_t;
                            handler.sa_flags = libc::SA_RESTART;
                            libc::sigemptyset(&mut handler.sa_mask);
                            super::signal_result(
                                libc::sigaction(signal, &handler, std::ptr::null_mut()),
                                io::Error::last_os_error,
                            )?;
                            Ok(old)
                        });
                    super::save_handler(&mut saved.0, signal, installed)?;
                }
            }
            Ok(saved)
        }

        // verus-boundary 8f9dfb6d6f2ebcd49b7179a0b57843737ba0571c07994853a4596cf94c4de1f4 Drop the saved dispositions and supply the pending atomic value and Unix raise call to finish_signal.
        fn finish(self, code: u8) -> u8 {
            drop(self);
            let signal = PENDING.swap(0, Ordering::Relaxed);
            super::finish_signal(code, signal, |signal| {
                // SAFETY: the original disposition is restored. Only signal
                // this process, after the directory removal command has exited.
                unsafe { libc::raise(signal) };
            })
        }
    }

    impl Drop for Signals {
        // verus-boundary 4ae78fe34e8b2f8c526f0be4768c2f7ee3bad6e1d578d6950d0e696d58c4ae74 Restore the saved sigaction for each Unix signal.
        fn drop(&mut self) {
            for (signal, old) in self.0.drain(..) {
                // SAFETY: restore the action read for this same signal.
                unsafe { libc::sigaction(signal, &old, std::ptr::null_mut()) };
            }
        }
    }

    // verus-boundary 565a58c8e1f7982371cf0e90bb59a69720d66e790028546d86d28d4a1269676d Bind atomic load and compare_exchange for the child result to observe_signal.
    fn observe_child(signal: Option<i32>) {
        let parent = PENDING.load(Ordering::Relaxed);
        super::observe_signal(parent, signal, |parent, next| {
            let _ = PENDING.compare_exchange(parent, next, Ordering::Relaxed, Ordering::Relaxed);
        });
    }

    // Source positions belong to the host whose original Bash diagnostics callers see.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Recipe {
        product: PathBuf,
        tests: PathBuf,
        sources: Vec<PathBuf>,
        lines: Lines,
        consumers: Option<Consumers>,
        managed: Option<crate::verified_bindings::managed_check::recipe::Managed>,
        temporary: Option<Temporary>,
        inner: Option<Inner>,
        dependencies: Option<Dependencies>,
        #[serde(default)]
        proofs: Vec<Proof>,
    }

    impl Recipe {
        // verus-boundary 8efa90b16f4a039d8eba34d9ecc164c400c04f4a09ffb404dec86b834658c5d0 Project deserialized recipe fields and compiler observations into compatible.
        fn accepts_managed(&self) -> bool {
            use crate::verified_bindings::managed_check::{CheckPlan, compatible};
            let plan = self.managed.as_ref().map(|plan| match plan {
                Managed::Closure(_) => CheckPlan::Closure,
                Managed::Split(plan) => {
                    CheckPlan::Split(!plan.links.is_empty(), plan.compiler.complete())
                }
                Managed::Bootstrap(plan) => {
                    CheckPlan::Bootstrap(!plan.binary.is_empty(), plan.compiler.complete())
                }
            });
            compatible(
                plan,
                self.temporary.is_some(),
                self.inner.is_some(),
                self.dependencies.is_some(),
                self.proofs.len(),
                self.sources.len(),
                self.consumers
                    .as_ref()
                    .map(|c| (!c.required.is_empty(), !c.exports.is_empty())),
            )
        }
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Dependencies {
        metadata_line: usize,
        format_each: bool,
        source_failure: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Inner {
        path: PathBuf,
        missing: String,
        physical_test_binary: Option<(String, String)>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Proof {
        failure: Option<String>,
        artifact: PathBuf,
        sources: Vec<PathBuf>,
        line: usize,
        signal_line: usize,
        signal_command: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Temporary {
        git_runner: Option<GitRunner>,
        select_binary: Option<SelectBinary>,
        root: PathBuf,
        cleanup_line: usize,
        source_signal_line: Option<usize>,
        test_binary: Option<(String, String)>,
        logical_test_binary: Option<(String, String)>,
        #[serde(default)]
        prepend_debug: bool,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct GitRunner {
        mkdir: usize,
        link: usize,
        encode: usize,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct SelectBinary {
        source: PathBuf,
        variable: String,
        line: usize,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Consumers {
        required: Vec<String>,
        failure: String,
        grep_line: usize,
        color_after_manifest: bool,
        #[serde(default)]
        exports: std::collections::BTreeMap<String, String>,
        physical_test_binary: Option<(String, String)>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Lines {
        install: usize,
        runner: usize,
        scratch_owner: usize,
        scratch: usize,
        format_product: usize,
        format_tests: usize,
        build: usize,
        test: usize,
        select: usize,
        sources: usize,
    }

    struct Entry<'a> {
        name: &'a OsStr,
        line: &'a OsStr,
        builtin: &'a OsStr,
        missing: &'a OsStr,
        exec_missing: &'a OsStr,
    }

    // Render translated bytes once. Program names are opaque, including percent signs.
    // verus-boundary 13558b7558f6b443f8138d7993760a83992e1ee17d132d33a9bed1328126d5ce Adapt OsStr bytes and advance through the format with verified token widths and substitutions.
    fn translated(format: &OsStr, name: &OsStr, line: usize) -> Vec<u8> {
        let mut bytes = format.as_bytes();
        let mut output = Vec::new();
        let number = line.to_string();
        while !bytes.is_empty() {
            let len = super::token_width(bytes);
            let used = super::render_token(
                &mut output,
                &bytes[..len],
                name.as_bytes(),
                number.as_bytes(),
            );
            bytes = &bytes[used..];
        }
        output
    }

    struct Site<'a>(&'a Entry<'a>, usize);

    // Bash 3 prints the source command (including unexpanded variables)
    // and both members of an interrupted foreground pipeline.
    // verus-boundary cd0e425a22d847c2bf054660117265a46ae5acd2c43296b7f13d35e1d8ac46ff Enumerate recipe sources and convert OS paths lossily for verified diagnostic argument appends.
    fn source_check(recipe: &Recipe) -> String {
        let mut text = r#"chrono-host-bootstrap check-compiler-sources native "$stem""#.to_owned();
        for path in &recipe.sources {
            super::source_argument(&mut text, &path.to_string_lossy());
        }
        text
    }

    // verus-boundary 59d63497f84f878df0455ea0a94e0f7e881ff1f9f15dd5ce761bbbcf99a9e7b5 Map ExitStatus and platform signal numbers into signal_label.
    fn signal_name(status: ExitStatus) -> Option<(&'static str, i32)> {
        let signal = status.signal()?;
        super::signal_label(signal, libc::SIGTERM, libc::SIGHUP, libc::SIGKILL)
            .map(|name| (name, signal))
    }

    // verus-boundary 13a3426ffa29d95d3188ad723dd9256f3f9df0fde7bb2cf529c49fa1ba658c9a Format native PID, signal name and shell status selected by member as a Bash pipeline diagnostic.
    fn pipeline_member(pid: u32, status: ExitStatus) -> String {
        use super::PipelineMember::*;
        let label = match super::member(signal_name(status), status.success(), status_code(status))
        {
            Signal((name, sig)) => format!("{name}: {sig}"),
            Done => "Done".to_string(),
            Exit(code) => format!("Exit {code}"),
        };
        format!("{pid:5} {label:23}")
    }

    impl Site<'_> {
        // verus-boundary bb5c1b12d95a16657dea23cc9e23785e0ecc9a19efe69b353432d02b00787118 Format the OS entry name, source line and diagnostic bytes for stderr.
        fn report(&self, code: u8, message: impl std::fmt::Display) -> u8 {
            let mut bytes = self.0.name.as_bytes().to_owned();
            bytes.push(b':');
            bytes.extend_from_slice(self.0.line.as_bytes());
            bytes.extend_from_slice(format!("{}: {message}", self.1).as_bytes());
            self.emit(code, bytes)
        }

        // verus-boundary 0c6ce3762b7b3073c300a3eb2ba69d83fb65015b2cf43335659a935d67fde01c Render the host-translated diagnostic and pass its bytes to stderr.
        fn builtin(&self, code: u8, message: impl std::fmt::Display) -> u8 {
            let mut bytes = translated(self.0.builtin, self.0.name, self.1);
            bytes.extend_from_slice(message.to_string().as_bytes());
            self.emit(code, bytes)
        }

        // verus-boundary 650ee95d1edbe667815804d451b1749f6f2984a3e4d20e24b43201ed0d3fe440 Write the diagnostic line to locked stderr and preserve the caller status.
        fn emit(&self, code: u8, mut bytes: Vec<u8>) -> u8 {
            use io::Write;
            bytes.push(b'\n');
            let _ = io::stderr().lock().write_all(&bytes);
            code
        }

        // verus-boundary 96c81394e37d3f93c4d188ada61693e5008a2fc48a3a632937267ffb9d3e7a48 Supply the OS error and program spelling and format the diagnostic chosen by command_diagnostic.
        fn launch_error(&self, program: &OsStr, err: io::Error) -> u8 {
            let name = program.to_string_lossy();
            super::command_diagnostic(
                false,
                err.kind() == io::ErrorKind::NotFound,
                !program.as_bytes().contains(&b'/'),
                |code| {
                    self.report(
                        code,
                        format_args!("{name}: {}", self.0.missing.to_string_lossy()),
                    );
                },
                |code| {
                    let detail = err.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    self.report(code, format_args!("{name}: {reason}"));
                },
            )
        }

        // verus-boundary dd0a64f888df99ae459589bae2c21ee82f2554969c40e9fb4e005094e0487d12 Pass wait errors and Unix child observations to child_code.
        fn run(&self, cmd: &mut Command) -> u8 {
            super::child_code(
                self.wait(cmd)
                    .map(|(_, status)| (status.code(), status.signal())),
            )
        }

        // verus-boundary d80a055242cf0e4a59e9281d768e0eeedc3c108490a7f9750d509290f1587c36 Supply Command spawn and Child wait, PID and OS status to waited.
        fn wait(&self, cmd: &mut Command) -> Result<(u32, ExitStatus), u8> {
            let spawn = cmd
                .spawn()
                .map_err(|e| self.launch_error(cmd.get_program(), e));
            super::waited(spawn, |mut child| {
                let status = child.wait().map_err(|e| self.report(1, e))?;
                Ok((child.id(), status))
            })
        }

        // verus-boundary 796a53f6f8bc7cad986712d23631350561f473b262c2c05cfea6fa26dc834132 Supply OS wait, signal, pid and terminal effects to foreground and report_foreground.
        fn foreground(
            &self,
            cmd: &mut Command,
            bash3: Option<bool>,
            source: impl FnOnce() -> (usize, String),
        ) -> u8 {
            let waited = super::foreground(
                self.wait(cmd),
                bash3,
                cmd.get_program().as_bytes().contains(&b'/'),
                cmd.get_program() == "rm",
            );
            super::report_foreground(
                waited,
                |(_, status)| observe_child(status.signal()),
                |(_, status)| signal_name(*status).map(|(name, _)| name),
                |label| eprintln!("{label}"),
                |&(pid, status)| {
                    let (line, command) = source();
                    Site(self.0, line).report(
                        1,
                        format_args!("{} {command}", pipeline_member(pid, status)),
                    );
                },
                |(_, status)| status_code(status),
            )
        }

        // verus-boundary dea89b2b36c040876ef16cda36cbc27018307dcc6e29ce8db173a072c7cb2dd5 Observe exec failure and the shell version and render the selected diagnostic for command_diagnostic.
        fn exec(&self, cmd: &mut Command, bash_major: &OsStr) -> u8 {
            let error = cmd.exec();
            let program = cmd.get_program();
            let searched = !program.as_bytes().contains(&b'/');
            let missing = error.kind() == io::ErrorKind::NotFound;
            super::command_diagnostic(
                bash_major == "3",
                missing,
                searched,
                |code| {
                    let mut bytes = translated(self.0.builtin, self.0.name, self.1);
                    bytes.extend_from_slice(b"exec: ");
                    bytes.extend(translated(self.0.exec_missing, program, self.1));
                    self.emit(code, bytes);
                },
                |code| {
                    let absolute = env::current_dir().unwrap_or_default().join(program);
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    self.report(code, format_args!("{}: {reason}", absolute.display()));
                },
            )
        }
    }

    // verus-boundary f2251e9e36ae23775fe20223e879aafb2295f3f34bf734bffac6a564114d9b39 Pass ExitStatus code and Unix signal to shell_exit.
    fn status_code(status: ExitStatus) -> u8 {
        shell_exit(status.code(), status.signal())
    }

    // verus-boundary f657b33d9eaec0d965f87f5671edcfc4f115e9db193cb51e7428bc7a18340edd Read nonempty OS environment values without Unicode conversion.
    fn nonempty(name: &str) -> Option<OsString> {
        env::var_os(name).filter(|v| !v.is_empty())
    }

    // verus-boundary a4f1f5f40f52151e5d626f34144166722a42fabf25875728519979634747da10 Print the native E_VERUS_COVERAGE diagnostic and return shell failure.
    fn coverage(message: &str) -> u8 {
        eprintln!("E_VERUS_COVERAGE: {message}");
        1
    }

    struct Local<'a> {
        entry: &'a Entry<'a>,
        bash_major: &'a OsStr,
        lines: &'a Lines,
        bootstrap: Option<&'a crate::verified_bindings::managed_check::recipe::Bootstrap>,
    }

    impl Operations<LocalStep> for Local<'_> {
        // verus-boundary 296b4c8c86e69b83e3905fca3f457ae325902dfc1021de767af0c5beb014240e Supply native install and harness invocations to run_local.
        fn apply(&mut self, step: LocalStep) -> u8 {
            super::run_local(
                step,
                self.bootstrap,
                |plan| managed::install(Site(self.entry, self.lines.install), plan),
                || {
                    Site(self.entry, self.lines.install)
                        .run(Command::new("/bin/sh").arg(".chrono-harness/ci/install.sh"))
                },
                || {
                    let mut path = env::var_os("PWD").unwrap_or_default();
                    path.push("/.chrono-harness/bin:");
                    path.push(env::var_os("PATH").unwrap_or_default());
                    Site(self.entry, self.lines.runner).exec(
                        Command::new(".chrono-harness/bin/chrono-harness")
                            .arg("check")
                            .env("PATH", path)
                            .env(
                                "CHRONO_CHECK_SOURCE",
                                nonempty("CHRONO_CHECK_SOURCE").unwrap_or_else(|| "local".into()),
                            ),
                        self.bash_major,
                    )
                },
            )
        }
    }

    struct Native<'a> {
        test_git: &'a mut Option<PathBuf>,
        recipe: &'a Recipe,
        bash3: Option<bool>,
        entry: &'a Entry<'a>,
        scratch: PathBuf,
        target: OsString,
        library: OsString,
        proof_program: PathBuf,
        exports_active: bool,
        offline: bool,
    }

    impl Native<'_> {
        // verus-boundary 86737980f118cf1c9299f72fdacb8040e2d0fd8041761a8570d82a946a2b99ec Read the optional serde dependency format flag for separate.
        fn separate_targets(&self) -> bool {
            super::separate(self.recipe.dependencies.as_ref().map(|d| d.format_each))
        }

        // verus-boundary 865b5c97eb12cd680bb7e74c38da124537afda84bee8557c7e6a0d9452ef849d Bind TMPDIR and OS environment writes to command_bindings and command_setting for targets, offline mode, Git and test exports.
        fn child(&self, program: impl AsRef<OsStr>) -> Command {
            let mut command = Command::new(program);
            command.env("TMPDIR", &self.scratch);
            let (shared, offline, exports) = super::command_bindings(
                self.separate_targets(),
                self.offline,
                &self.target,
                self.recipe.consumers.as_ref(),
                self.exports_active,
            );
            let command = super::command_setting(command, shared, |mut cmd, path| {
                cmd.env("CARGO_TARGET_DIR", path);
                cmd
            });
            let command = super::command_setting(command, offline, |mut cmd, flag| {
                cmd.env("CARGO_NET_OFFLINE", flag);
                cmd
            });
            let command =
                super::command_setting(command, self.test_git.as_ref(), |mut cmd, path| {
                    cmd.env("CHRONO_TEST_GIT", path);
                    cmd
                });
            super::command_setting(command, exports, |mut command, consumers| {
                for (name, binary) in &consumers.exports {
                    command.env(name, Path::new(&self.target).join("debug").join(binary));
                }
                command
            })
        }

        // verus-boundary f3eb95b38696824d26eb76a07eeb08f73e7f6647598e0a2fc0fe2338eab154a5 Run Cargo with redirected output, decode packages and provide native paths and source observations to manifest_for, package_allowed and metadata_exit.
        fn metadata(&self, testing: bool) -> u8 {
            let policy = self.recipe.dependencies.as_ref().unwrap();
            let manifest = super::manifest_for(testing, &self.recipe.product, &self.recipe.tests);
            let path = self.scratch.join("dependencies.json");
            let site = Site(self.entry, policy.metadata_line);
            super::redirected(
                File::create(&path),
                |output| {
                    let status = site.run(
                        self.child("cargo")
                            .args(["metadata", "--locked", "--all-features", "--manifest-path"])
                            .arg(manifest)
                            .args(["--format-version", "1"])
                            .stdout(output),
                    );
                    let valid = super::metadata_status(status, || {
                        let cwd = env::current_dir().map_err(|e| site.report(1, e))?;
                        let product = cwd.join(&self.recipe.product);
                        let tests = cwd.join(&self.recipe.tests);
                        let metadata: Option<serde_json::Value> = fs::read(&path)
                            .ok()
                            .and_then(|data| serde_json::from_slice(&data).ok());
                        let packages = metadata
                            .as_ref()
                            .and_then(|data| data["packages"].as_array());
                        Ok(super::valid_packages(packages.map(Vec::len), |index| {
                            let package =
                                &packages.expect("index belongs to decoded package list")[index];
                            use super::PackageSource;
                            let source = match &package["source"] {
                                serde_json::Value::Null => {
                                    PackageSource::Local(package["manifest_path"].as_str())
                                }
                                serde_json::Value::String(source) => PackageSource::Remote(source),
                                _ => PackageSource::Invalid,
                            };
                            super::package_allowed(
                                source,
                                |path| {
                                    super::local_manifest(
                                        path.as_bytes(),
                                        product.as_os_str().as_bytes(),
                                        tests.as_os_str().as_bytes(),
                                        policy.format_each,
                                        testing,
                                    )
                                },
                                |source| {
                                    super::remote_source(
                                        source.as_bytes(),
                                        source.to_lowercase().as_bytes(),
                                    )
                                },
                            )
                        }))
                    });
                    super::metadata_exit(
                        valid,
                        policy.format_each,
                        || {
                            eprintln!("unexpected dependency source in {}", manifest.display());
                        },
                        || {
                            let project = manifest
                                .parent()
                                .and_then(Path::file_name)
                                .unwrap_or_default();
                            eprintln!(
                                "unexpected source in {} dependencies",
                                project.to_string_lossy()
                            );
                        },
                    )
                },
                |error| {
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    site.report(1, format_args!("{}: {reason}", path.display()))
                },
            )
        }

        // verus-boundary f19be0cb9000ce60d7a5f4fc70993d5bbdb9f0e2ab8b17db80371eb7901398f3 Run the Cargo fmt invocation at the recorded source position using foreground.
        fn format(&self, manifest: &Path, line: usize) -> u8 {
            Site(self.entry, line).foreground(
                self.child("cargo")
                    .args(["fmt", "--check", "--manifest-path"])
                    .arg(manifest),
                self.bash3,
                || {
                    (
                        line,
                        format!("cargo fmt --check --manifest-path {}", manifest.display()),
                    )
                },
            )
        }

        // verus-boundary 3ff9815c4cda0351da3ab10b6d32d7845e32eb63945ad115af72c2cd6ccc07c1 Bind Cargo, the registered managed binary, native target paths and the output file to build_output, command_setting and redirected.
        fn build(&self) -> u8 {
            let mut cmd = self.child("cargo");
            cmd.args(["build", "--locked"]);
            let binary = match &self.recipe.managed {
                Some(Managed::Bootstrap(plan)) => Some(&plan.binary),
                _ => None,
            };
            let (log, binary, target) = super::build_output(binary, self.separate_targets());
            let cmd = super::command_setting(cmd, binary, |mut cmd, name| {
                cmd.arg("--bin").arg(name);
                cmd
            });
            let path = self.scratch.join(log);
            let site = Site(self.entry, self.recipe.lines.build);
            super::redirected(
                File::create(&path),
                |output| {
                    let mut cmd = cmd;
                    cmd.arg("--message-format=json-render-diagnostics");
                    let mut cmd = super::command_setting(cmd, target, |mut cmd, directory| {
                        cmd.arg("--target-dir").arg(self.scratch.join(directory));
                        cmd
                    });
                    site.foreground(
                cmd.arg("--manifest-path")
                    .arg(&self.recipe.product)
                    .stdout(output),
                self.bash3,
                || (site.1, r#"cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/build.jsonl""#.to_owned()),
            )
                },
                |error| {
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    site.report(1, format_args!("{}: {reason}", path.display()))
                },
            )
        }

        // verus-boundary 45334f6290041322686d002d22ec14a2dba74b61a1bbf9d455afe64aedd40399 Capture the compiler output selection, check native access and pass both observations to selection_output and export_binary.
        fn select_executable(&self, binary: &SelectBinary, test: &mut Command) -> u8 {
            let select = || -> io::Result<_> {
                let root = env::current_dir()?;
                self.child("chrono-harness")
                    .args(["compiler-output-v1", "select-cargo-bin"])
                    .arg(root.join(&self.recipe.product))
                    .arg(root.join(&binary.source))
                    .stdin(File::open(self.scratch.join("build.jsonl"))?)
                    .stderr(Stdio::inherit())
                    .output()
            };
            let path = super::selection_output(
                select()
                    .map(|output| (output.status.success(), output.stdout))
                    .map_err(|e| {
                        Site(self.entry, binary.line).launch_error(OsStr::new("chrono-harness"), e)
                    }),
            );
            let selected = path.is_some();
            let bytes = path.unwrap_or_default();
            let end = crate::template::command_path_end(&bytes);
            let file = OsString::from_vec(crate::verified_bindings::hosted_setup::shell_bytes(
                &bytes[..end],
            ));
            let accessible =
                rustix::fs::access(Path::new(&file), rustix::fs::Access::EXEC_OK).is_ok();
            super::export_binary(
                selected,
                accessible,
                || {
                    test.env(&binary.variable, file);
                },
                |message| {
                    coverage(message);
                },
            )
        }

        // verus-boundary feda5eb0e0b06292c705129d9df358a82c190b56bc8fbe1f2e3cb5d2e1f03cc9 Configure native Cargo and tee handles, environment and signal diagnostics, with verified setup, pipeline status and first missing consumer.
        fn test(&mut self) -> u8 {
            let recipe = self.recipe;
            let site = Site(self.entry, recipe.lines.test);
            let Some(consumers) = &recipe.consumers else {
                let mut test = self.child("cargo");
                test.args(["test", "--locked", "--manifest-path"])
                    .arg(&recipe.tests);
                if let Some((name, binary)) = recipe
                    .inner
                    .as_ref()
                    .and_then(|i| i.physical_test_binary.as_ref())
                {
                    let target = fs::canonicalize(&self.target).unwrap_or_else(|error| {
                        let detail = error.to_string();
                        let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                        site.builtin(
                            1,
                            format_args!("cd: {}: {reason}", self.target.to_string_lossy()),
                        );
                        PathBuf::from("/")
                    });
                    test.env(name, target.join("debug").join(binary));
                }
                if let Some(temporary) = &recipe.temporary {
                    let selection = temporary
                        .select_binary
                        .as_ref()
                        .map(|binary| self.select_executable(binary, &mut test));
                    let status =
                        super::test_setup(selection, temporary.git_runner.as_ref(), |lines| {
                            let mut fixture = Fixture {
                                native: self,
                                lines,
                                test: &mut test,
                            };
                            execute(&super::fixture_steps(), &mut fixture)
                        });
                    if status != 0 {
                        return status;
                    }
                    let debug = Path::new(&self.target).join("debug");
                    if let Some((name, program)) = &temporary.test_binary {
                        let physical = fs::canonicalize(&debug).unwrap_or_else(|error| {
                            let detail = error.to_string();
                            let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                            site.builtin(1, format_args!("cd: {}: {reason}", debug.display()));
                            PathBuf::from("/")
                        });
                        test.env(name, physical.join(program));
                    }
                    if let Some((name, program)) = &temporary.logical_test_binary {
                        test.env(name, debug.join(program));
                    }
                    if temporary.prepend_debug {
                        let mut path = debug.into_os_string();
                        path.push(":");
                        path.push(env::var_os("PATH").unwrap_or_default());
                        test.env("PATH", path);
                    }
                }
                return site.foreground(&mut test, self.bash3, || {
                    let mut text = String::new();
                    if let Some(t) = &recipe.temporary {
                        if let Some(binary) = &t.select_binary {
                            text.push_str(&format!(r#"{}="$executable" "#, binary.variable));
                        }
                        if let Some((key, binary)) = &t.test_binary {
                            text.push_str(&format!(
                                r#"{key}="$(cd "$CARGO_TARGET_DIR/debug" && pwd -P)/{binary}" "#
                            ));
                        }
                        if let Some((key, binary)) = &t.logical_test_binary {
                            text.push_str(&format!(r#"{key}="$CARGO_TARGET_DIR/debug/{binary}" "#));
                        }
                        if t.prepend_debug {
                            text.push_str(r#"PATH="$CARGO_TARGET_DIR/debug:$PATH" "#);
                        }
                    }
                    text.push_str(&format!(
                        "cargo test --locked --manifest-path {}",
                        recipe.tests.display()
                    ));
                    if recipe
                        .temporary
                        .as_ref()
                        .is_some_and(|t| t.git_runner.is_some())
                    {
                        text.push_str(r#" --config "target.'cfg(all())'.runner=$test_runner""#);
                    }
                    (site.1, text)
                });
            };
            self.exports_active = !consumers.exports.is_empty();
            let mut test = self.child("cargo");
            test.arg("test");
            if !consumers.color_after_manifest {
                test.args(["--color", "never"]);
            }
            test.arg("--locked");
            if self.separate_targets() {
                test.arg("--target-dir").arg(self.scratch.join("tests"));
            }
            test.arg("--manifest-path").arg(&recipe.tests);
            if matches!(recipe.managed, Some(Managed::Closure(_))) {
                let path = format!("PATH={}", self.scratch.join("test-bin").display());
                let runner = serde_json::json!(["/usr/bin/env", path]);
                test.arg("--config")
                    .arg(format!("target.'cfg(all())'.runner={runner}"));
            }
            if consumers.color_after_manifest {
                test.args(["--color", "never"]);
            }
            test.args(["--", "--format", "pretty"]);
            if let Some((name, binary)) = &consumers.physical_test_binary {
                let target = fs::canonicalize(&self.target).unwrap_or_else(|error| {
                    let detail = error.to_string();
                    let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                    site.builtin(
                        1,
                        format_args!("cd: {}: {reason}", self.target.to_string_lossy()),
                    );
                    PathBuf::from("/")
                });
                test.env(name, target.join("debug").join(binary));
            }

            let log = self.scratch.join("tests.log");
            let (reader, writer) = match io::pipe() {
                Ok(pipe) => pipe,
                Err(error) => return site.report(1, error),
            };
            let cargo = test.stdout(writer).spawn();
            drop(test);
            let tee = site.wait(self.child("tee").arg(&log).stdin(reader));
            let cargo = match cargo {
                Ok(mut child) => child
                    .wait()
                    .map(|status| (child.id(), status))
                    .map_err(|e| site.report(1, e)),
                Err(error) => Err(site.launch_error(OsStr::new("cargo"), error)),
            };
            if let (Some(legacy), Ok((left, test)), Ok((right, log))) = (self.bash3, cargo, tee) {
                observe_child(test.signal().or(log.signal()));
                if signal_name(test).is_some() || signal_name(log).is_some() {
                    if legacy {
                        site.report(1, format_args!("{} cargo test --color never --locked --manifest-path {} -- --format pretty\n     {} | tee \"$scratch/tests.log\"",
                            pipeline_member(left, test), recipe.tests.display(), pipeline_member(right, log)));
                    } else if let Some((label, _)) = signal_name(log).or_else(|| signal_name(test))
                    {
                        eprintln!("{label}");
                    }
                }
            }
            let test_status = cargo.map_or_else(|code| code, |(_, status)| status_code(status));
            let tee_status = tee.map_or_else(|code| code, |(_, status)| status_code(status));
            super::consumer_check(
                test_status,
                tee_status,
                self.separate_targets(),
                || {
                    Site(self.entry, consumers.grep_line).run(
                        self.child("cargo")
                            .args(["run", "--quiet", "--locked", "--manifest-path"])
                            .arg(&recipe.product)
                            .arg("--target-dir")
                            .arg(self.scratch.join("product"))
                            .args(["--example", "required_consumers", "--"])
                            .arg(&log)
                            .args(&consumers.required),
                    )
                },
                || {
                    super::check_consumers(
                        consumers.required.len(),
                        |i| {
                            let name = &consumers.required[i];
                            Site(self.entry, consumers.grep_line).foreground(
                                self.child("grep")
                                    .arg("-Fxq")
                                    .arg(format!("test {name} ... ok"))
                                    .arg(&log),
                                self.bash3,
                                || {
                                    (
                                        consumers.grep_line.saturating_sub(1),
                                        r#"grep -Fxq "test $consumer ... ok" "$scratch/tests.log""#
                                            .to_owned(),
                                    )
                                },
                            )
                        },
                        |i| {
                            coverage(&format!("{}: {}", consumers.failure, consumers.required[i]));
                        },
                    )
                },
            )
        }

        // verus-boundary 4d89ce1fb6b0178c1951174e48ac89e607bc90d073c9959019f152e8156df715 Read current directory and process output for choose_library and save_library.
        fn select(&mut self) -> u8 {
            let bootstrap = match &self.recipe.managed {
                Some(Managed::Bootstrap(plan)) => Some(plan),
                _ => None,
            };
            super::choose_library(
                self,
                bootstrap,
                |native, plan| native.select_candidate(plan),
                |native| {
                    let mut cmd = native.child("chrono-host-bootstrap");
                    let cwd = match env::current_dir() {
                        Ok(dir) => dir,
                        Err(error) => {
                            eprintln!("{error}");
                            return coverage("native library was not identified");
                        }
                    };
                    cmd.arg("select-native-cargo-library")
                        .arg(cwd.join(&native.recipe.product))
                        .arg(native.scratch.join("build.jsonl"))
                        .stdin(Stdio::inherit())
                        .stderr(Stdio::inherit());
                    let output = cmd.output();
                    if let Ok(result) = &output {
                        observe_child(result.status.signal());
                    }
                    let selected = super::selection_output(
                        output
                            .map(|result| (result.status.success(), result.stdout))
                            .map_err(|e| {
                                Site(native.entry, native.recipe.lines.select)
                                    .launch_error(cmd.get_program(), e)
                            }),
                    );
                    super::save_library(
                        selected,
                        |bytes| {
                            let end = crate::template::command_path_end(&bytes);
                            native.library = OsString::from_vec(
                                crate::verified_bindings::hosted_setup::shell_bytes(&bytes[..end]),
                            );
                        },
                        || coverage("native library was not identified"),
                    )
                },
            )
        }
    }

    struct Fixture<'a, 'b> {
        native: &'a mut Native<'b>,
        lines: &'a GitRunner,
        test: &'a mut Command,
    }

    impl Operations<super::FixtureStep> for Fixture<'_, '_> {
        // verus-boundary 548af2b9bed7f4ee8f42f14d27f3e24aa5758cfb13f893b8b61012fbe67322e5 Adapt executable lookup, link and runner commands to fixture_action and read the pending signal only on fixture_exit's ordinary return path.
        fn apply(&mut self, step: super::FixtureStep) -> u8 {
            let bin = self.native.scratch.join("test-bin");
            let status = super::fixture_action(
                self,
                step,
                |fixture| {
                    let path = super::required_git(
                        super::super::development::executable(OsStr::new("chrono-test-git")),
                        || eprintln!("chrono-test-git is required by filemap tests"),
                    )?;
                    fixture.test.env("CHRONO_TEST_GIT", &path);
                    *fixture.native.test_git = Some(path);
                    Ok(0)
                },
                |fixture| {
                    let native = &mut fixture.native;
                    Site(native.entry, fixture.lines.mkdir).foreground(
                        native.child("mkdir").arg(&bin),
                        native.bash3,
                        || (fixture.lines.mkdir, r#"mkdir "$scratch/test-bin""#.into()),
                    )
                },
                |fixture| {
                    let native = &mut fixture.native;
                    Site(native.entry, fixture.lines.link).foreground(
                        native
                            .child("ln")
                            .arg("-s")
                            .arg(native.test_git.as_ref().unwrap())
                            .arg(bin.join("git")),
                        native.bash3,
                        || {
                            (
                                fixture.lines.link,
                                r#"ln -s "$CHRONO_TEST_GIT" "$scratch/test-bin/git""#.into(),
                            )
                        },
                    )
                },
                |fixture| {
                    let native = &mut fixture.native;
                    let mut path = OsString::from("PATH=");
                    path.push(&bin);
                    path.push(":");
                    path.push(env::var_os("PATH").unwrap_or_default());
                    let output = native
                        .child("jq")
                        .args(["-cn", "--arg", "path"])
                        .arg(path)
                        .arg(r#"["/usr/bin/env", $path]"#)
                        .stdin(Stdio::inherit())
                        .stderr(Stdio::inherit())
                        .output();
                    let mut bytes = super::temporary_output(
                        output
                            .map(|out| (out.status.success(), status_code(out.status), out.stdout)),
                        |error| {
                            Site(native.entry, fixture.lines.encode)
                                .launch_error(OsStr::new("jq"), error)
                        },
                    )?;
                    bytes.truncate(crate::template::command_path_end(&bytes));
                    let mut value = OsString::from("target.'cfg(all())'.runner=");
                    value.push(OsString::from_vec(bytes));
                    fixture.test.arg("--config").arg(value);
                    Ok(0)
                },
            );
            super::fixture_exit(status, || PENDING.load(Ordering::Relaxed))
        }
    }

    impl Operations<usize> for Native<'_> {
        // verus-boundary 0dba90cbd593dcb2e294acf98d767d64b3ee00298c272654a3bf670f5cfd9164 Supply the source-check status, coverage writer and pending signal to report_proof and stop_after_wait.
        fn apply(&mut self, index: usize) -> u8 {
            let proof = &self.recipe.proofs[index];
            let status = Site(self.entry, proof.line).foreground(
                self.child(&self.proof_program)
                    .args(["check-compiler-sources", "proof"])
                    .arg(&proof.artifact)
                    .args(&proof.sources),
                self.bash3,
                || (proof.signal_line, proof.signal_command.clone()),
            );
            let status = super::report_proof(status, proof.failure.as_deref(), |message| {
                coverage(message);
            });
            super::stop_after_wait(status, PENDING.load(Ordering::Relaxed))
        }
    }

    impl Operations<Step> for Native<'_> {
        // verus-boundary 82275e9f3cd3a2f165a10e137ceb49c2233588e13ac595f5aa9b3e7467dedf67 Read pending signals and run selected metadata, build and source commands through native_action and source_status.
        fn apply(&mut self, step: Step) -> u8 {
            let r = self.recipe;
            let pending = PENDING.load(Ordering::Relaxed);
            super::before_effect(pending, || {
                let status = super::native_action(
                    self,
                    step,
                    |native, tests| native.metadata(tests),
                    |native| native.offline = true,
                    |native, tests| {
                        let (manifest, line) = if tests {
                            (&r.tests, r.lines.format_tests)
                        } else {
                            (&r.product, r.lines.format_product)
                        };
                        native.format(manifest, line)
                    },
                    |native| native.build(),
                    |native| native.test(),
                    |native| native.select(),
                    |native| {
                        // Bash retains the first lookup for subsequent proof commands.
                        super::remember_program(
                            !r.proofs.is_empty(),
                            &mut native.proof_program,
                            || {
                                super::super::development::executable(OsStr::new(
                                    "chrono-host-bootstrap",
                                ))
                            },
                        );
                        let status = Site(native.entry, r.lines.sources).foreground(
                            native
                                .child(&native.proof_program)
                                .args(["check-compiler-sources", "native"])
                                .arg(&native.library)
                                .args(&r.sources),
                            native.bash3,
                            || {
                                (
                                    r.temporary.as_ref().map_or(r.lines.sources, |t| {
                                        t.source_signal_line
                                            .unwrap_or_else(|| t.cleanup_line.saturating_sub(1))
                                    }),
                                    source_check(r),
                                )
                            },
                        );

                        let registration = match &r.managed {
                            Some(Managed::Closure(plan)) => Some(plan.source_failure.as_str()),
                            _ => None,
                        };
                        super::source_status(
                            status,
                            registration,
                            matches!(&r.managed, Some(Managed::Bootstrap(_))),
                            r.dependencies
                                .as_ref()
                                .map_or("native library differs from required sources", |d| {
                                    d.source_failure.as_str()
                                }),
                            coverage,
                        )
                    },
                );
                super::stop_after_wait(status, PENDING.load(Ordering::Relaxed))
            })
        }
    }

    // verus-boundary 42840c0a93aa5994fc93f155407989320a11f4c7e6f0fb2f1ea5ff29db486a57 Initialize native paths and supply registered, candidate, dependency and direct work to execute_plan.
    fn run_native(
        recipe: &Recipe,
        entry: &Entry<'_>,
        scratch: PathBuf,
        bash3: Option<bool>,
        test_git: &mut Option<PathBuf>,
    ) -> u8 {
        let target =
            nonempty("CARGO_TARGET_DIR").unwrap_or_else(|| scratch.join("cargo").into_os_string());
        let mut native = Native {
            test_git,
            recipe,
            bash3,
            entry,
            scratch,
            target,
            library: OsString::new(),
            proof_program: PathBuf::from("chrono-host-bootstrap"),
            exports_active: false,
            offline: false,
        };
        let (registration, bootstrap) = match &recipe.managed {
            Some(Managed::Closure(plan)) => (Some(plan), None),
            Some(Managed::Bootstrap(plan)) => (None, Some(plan)),
            _ => (None, None),
        };
        let plan = super::native_plan(
            registration,
            bootstrap,
            recipe.dependencies.as_ref().map(|d| d.format_each),
            recipe.consumers.is_some(),
            recipe.temporary.is_some(),
            recipe.inner.is_some(),
        );
        super::execute_plan(
            &mut native,
            plan,
            |state, plan| state.registration(plan),
            |state, first| {
                let code = execute(&native_steps(first), state);
                (state, code)
            },
            |state, each| {
                let code = execute(&super::dependency_steps(each), state);
                (state, code)
            },
            |state, plan, code| state.compiler_receipts(&plan.compiler, code, true),
            |state, code| super::check_proofs(code, recipe.proofs.len(), state),
        )
    }

    struct Directory<'a> {
        test_git: Option<PathBuf>,
        recipe: &'a Recipe,
        entry: &'a Entry<'a>,
        temporary: &'a Temporary,
        protection: Option<ComponentScratch>,
        bash3: bool,
        scratch: PathBuf,
    }

    impl Operations<super::DirectoryStep> for Directory<'_> {
        // verus-boundary e1e9eb3df8122cc7405c48fe350a451c0f5086cbbbf0eaed3ca4158e4be6c5e8 Bind directory_action to the native runner and guard lifetime, with pending signal and removal via cleanup_guard.
        fn apply(&mut self, step: super::DirectoryStep) -> u8 {
            super::directory_action(
                step,
                self,
                |state| state.create(),
                |state| {
                    run_native(
                        state.recipe,
                        state.entry,
                        state.scratch.clone(),
                        Some(state.bash3),
                        &mut state.test_git,
                    )
                },
                |state, code| {
                    state
                        .protection
                        .take()
                        .unwrap()
                        .retain(&state.scratch, code)
                },
                |state| {
                    let guard = state.protection.take().unwrap();
                    let signal = PENDING.load(Ordering::Relaxed);
                    super::cleanup_guard(
                        guard,
                        signal,
                        |guard, code| guard.retain(&state.scratch, code),
                        |guard| {
                            guard
                                .release(&state.scratch, || {
                                    let target =
                                        nonempty("CARGO_TARGET_DIR").unwrap_or_else(|| {
                                            state.scratch.join("cargo").into_os_string()
                                        });
                                    Site(
                                        state.entry,
                                        super::trap_line(state.bash3, state.temporary.cleanup_line),
                                    )
                                    .foreground(
                                        Command::new("rm")
                                            .envs(
                                                state
                                                    .test_git
                                                    .iter()
                                                    .map(|p| ("CHRONO_TEST_GIT", p)),
                                            )
                                            .args(["-rf", "--"])
                                            .arg(&state.scratch)
                                            .env("TMPDIR", &state.scratch)
                                            .env("CARGO_TARGET_DIR", target),
                                        Some(state.bash3),
                                        || {
                                            let last = state.recipe.proofs.last().map_or_else(
                                                || source_check(state.recipe),
                                                |proof| proof.signal_command.clone(),
                                            );
                                            (state.temporary.cleanup_line, last)
                                        },
                                    )
                                })
                                .unwrap_or_else(|e| {
                                    Site(state.entry, state.temporary.cleanup_line).report(1, e)
                                })
                        },
                    )
                },
            )
        }
    }

    impl Directory<'_> {
        // verus-boundary e3567df2830ace6fc17cd5d096da710d95e3adda4ea5bf8659ad80060ca1661f Supply cwd, mkdir, gate, mktemp and lease operations to with_location, allocate_directory, temporary_output and protect_directory.
        fn create(&mut self) -> u8 {
            let Self {
                recipe,
                entry,
                temporary,
                ..
            } = *self;
            let owner = Site(entry, recipe.lines.scratch_owner);
            super::with_location(
                env::current_dir(),
                |cwd| ComponentScratch::location(cwd, &temporary.root),
                |cwd, business| {
                    let root = cwd.join(business);
                    let mkdir = owner.run(Command::new("mkdir").arg("-p").arg(&root));
                    super::allocate_directory(
                        mkdir,
                        || {
                            ComponentScratch::prepare(&cwd, business)
                                .map_err(|error| owner.report(1, error))
                        },
                        || {
                            let output = Command::new("mktemp")
                                .arg("-d")
                                .arg(root.join("check-XXXXXXXXXXXXXXXX"))
                                .stdin(Stdio::inherit())
                                .stderr(Stdio::inherit())
                                .output();
                            super::temporary_output(
                                output.map(|result| {
                                    (
                                        result.status.success(),
                                        status_code(result.status),
                                        result.stdout,
                                    )
                                }),
                                |error| {
                                    Site(entry, recipe.lines.scratch)
                                        .launch_error(OsStr::new("mktemp"), error)
                                },
                            )
                        },
                        |gate, mut bytes| {
                            bytes.truncate(crate::template::command_path_end(&bytes));
                            self.scratch = PathBuf::from(OsString::from_vec(bytes));
                            super::protect_directory(
                                &mut self.protection,
                                ComponentScratch::claim(cwd.clone(), business, gate, &self.scratch),
                                |error| Site(entry, recipe.lines.scratch).report(1, error),
                            )
                        },
                    )
                },
                |error| owner.report(1, error),
            )
        }
    }

    mod managed {
        use super::super::{RegistrationStep, closure_reply, metadata_input, registration_steps};
        use super::*;
        use crate::verified_bindings::managed_check::recipe::Registration;

        struct RegistrationRun<'a, 'b> {
            native: &'a mut Native<'b>,
            plan: &'a Registration,
        }

        impl Operations<RegistrationStep> for RegistrationRun<'_, '_> {
            // verus-boundary b5273a4b1c7d640d3b9294c59970bfd264eb53498098b074c078e3c6ccb37911 Supply recipe commands, Git lookup, exports and symlinks to verified registration dispatch.
            fn apply(&mut self, step: RegistrationStep) -> u8 {
                let plan = self.plan;
                super::super::registration_action(
                    &mut *self.native,
                    step,
                    |native| native.format(&plan.fixture, plan.fixture_fmt),
                    |native, action| native.apply(action),
                    |native| native.closure(plan),
                    |native| native.build(),
                    |native| {
                        native.exports_active = true;
                        let git = crate::verified_bindings::development::executable(OsStr::new(
                            "chrono-test-git",
                        ));
                        super::super::save_library(
                            git,
                            |path| *native.test_git = Some(path),
                            || {
                                eprintln!("chrono-test-git is required by registration tests");
                                1
                            },
                        )
                    },
                    |native| {
                        Site(native.entry, plan.mkdir)
                            .run(native.child("mkdir").arg(native.scratch.join("test-bin")))
                    },
                    |native| {
                        Site(native.entry, plan.link_git).run(
                            native
                                .child("ln")
                                .arg("-s")
                                .arg(native.test_git.as_ref().expect("FindGit succeeded"))
                                .arg(native.scratch.join("test-bin/git")),
                        )
                    },
                    |native| {
                        Site(native.entry, plan.link_cli).run(
                            native
                                .child("ln")
                                .arg("-s")
                                .arg(Path::new(&native.target).join("debug").join(&plan.test_cli))
                                .arg(native.scratch.join("test-bin/chrono-harness")),
                        )
                    },
                )
            }
        }

        impl Native<'_> {
            // verus-boundary 7df3c6d94e9554a214e6ead020a059bbf8aa1f16824ad9bbc46fec5da9b5cf1f Bind the native recipe and current invocation to execute with registration_steps.
            pub(super) fn registration(&mut self, plan: &Registration) -> u8 {
                execute(
                    &registration_steps(),
                    &mut RegistrationRun { native: self, plan },
                )
            }

            // verus-boundary 8dd2dc564370f9fdd2127f7a8071a84ef656af2ceb936988f5bc1f91386d827f Execute metadata and closure commands and format native diagnostics around verified request, reply precedence and error exit mapping.
            fn closure(&self, plan: &Registration) -> u8 {
                use io::Write;
                let output = match self
                    .child("cargo")
                    .args([
                        "metadata",
                        "--locked",
                        "--format-version",
                        "1",
                        "--filter-platform",
                        "host-tuple",
                        "--manifest-path",
                    ])
                    .arg(&self.recipe.tests)
                    .stdin(Stdio::inherit())
                    .stderr(Stdio::inherit())
                    .output()
                {
                    Ok(out) => out,
                    Err(e) => {
                        return Site(self.entry, plan.metadata)
                            .launch_error(OsStr::new("cargo"), e);
                    }
                };

                let metadata = status_code(output.status);
                let request = match metadata_input(metadata, output.stdout.len(), || {
                    plan.request(&output.stdout)
                }) {
                    Ok(request) => request,
                    Err(error) => {
                        return super::super::closure_failure(
                            error,
                            |()| unreachable!("no pipe write during metadata decoding"),
                            || eprintln!("missing Cargo metadata output"),
                            |e| eprintln!("{e}"),
                        );
                    }
                };
                let site = Site(self.entry, plan.closure);
                let (exchange, env) = match crate::compiler::exchange("closure-v1", &request) {
                    Ok(setup) => setup,
                    Err(e) => return site.report(1, e),
                };
                let mut graph = match self
                    .child("chrono-judge-filemap")
                    .envs(env)
                    .arg("closure-v1")
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .spawn()
                {
                    Ok(child) => child,
                    Err(e) => return site.launch_error(OsStr::new("chrono-judge-filemap"), e),
                };
                let write = graph
                    .stdin
                    .take()
                    .unwrap()
                    .write_all(exchange.input(&request));
                let result = match graph.wait_with_output() {
                    Ok(out) => out,
                    Err(e) => return site.report(1, e),
                };

                let status = status_code(result.status);
                let stdout = match super::super::closure_bytes(
                    metadata,
                    status,
                    write.is_ok(),
                    result.stdout,
                    |bytes| exchange.finish(bytes),
                ) {
                    Ok(bytes) => bytes,
                    Err(e) => return site.report(1, e),
                };
                match closure_reply(metadata, status, write, stdout.len(), || {
                    plan.assess(&stdout).err()
                }) {
                    Ok(()) => 0,
                    Err(error) => super::super::closure_failure(
                        error,
                        |e| {
                            site.report(1, e);
                        },
                        || eprintln!("missing closure output"),
                        |e| {
                            let line = stdout.split_inclusive(|byte| *byte == b'\n').count();
                            eprintln!("jq: error (at <stdin>:{line}): {e}");
                        },
                    ),
                }
            }
        }
        use crate::verified_bindings::managed_check::{
            self as policy, Phase, ProofMode,
            recipe::{self, Bootstrap, Compiler, Split},
        };

        // verus-boundary 6f8a132f4436044b004838bcb280c69e866111df02cc210a44bec9b3f0786165 Read Action and mise availability and execute the program selected by install_with.
        pub(super) fn install(site: Site<'_>, plan: &Bootstrap) -> u8 {
            let explicit = nonempty("CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE");
            let actions = env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
            let mise =
                || crate::verified_bindings::development::executable(OsStr::new("mise")).is_some();
            super::super::install_with(
                policy::install_source(actions, explicit.is_some(), mise),
                || Command::new(explicit.unwrap()),
                || {
                    let mut command = Command::new("mise");
                    command.args(["exec", "--", &plan.binary]);
                    command
                },
                || eprintln!("Install mise and run mise trust in the checkout"),
                |mut program| {
                    crate::verified_bindings::hosted_setup::check_request(
                        recipe::declaration(),
                        |arguments| site.run(program.args(arguments)),
                    )
                },
            )
        }

        // verus-boundary 6edd59974c7d01beea7b70c2e679637834711173217d6fb470121f588584385b Capture process status and Unix bytes using capture_result, command_path_end and shell_bytes.
        fn capture(site: Site<'_>, command: &mut Command) -> Result<OsString, u8> {
            let output = command
                .stderr(Stdio::inherit())
                .output()
                .map_err(|e| site.launch_error(command.get_program(), e))?;
            let value = super::super::capture_result(
                output.status.success(),
                status_code(output.status),
                output.stdout,
            )?;
            let end = crate::template::command_path_end(&value);
            Ok(OsString::from_vec(
                crate::verified_bindings::hosted_setup::shell_bytes(&value[..end]),
            ))
        }

        impl Native<'_> {
            // verus-boundary b12d0d3fe0e24515bec65589316279a8ebf537ad2eec5548818e933d601190f0 Read the Cargo log and obtain candidate and library paths for candidate_pair and save_candidate.
            pub(super) fn select_candidate(&mut self, plan: &Bootstrap) -> u8 {
                let site = Site(self.entry, plan.select_bin);
                let product = match env::current_dir() {
                    Ok(cwd) => cwd.join(&self.recipe.product),
                    Err(e) => return site.report(1, e),
                };
                let log = self.scratch.join("cargo.jsonl");
                let input = match File::open(&log) {
                    Ok(file) => file,
                    Err(e) => return site.report(1, format_args!("{}: {e}", log.display())),
                };
                let selected = capture(
                    site,
                    self.child("chrono-harness")
                        .args(["compiler-output-v1", "select-cargo-bin"])
                        .arg(&product)
                        .stdin(input),
                );
                let pair = super::super::candidate_pair(selected, |program| {
                    capture(
                        Site(self.entry, self.recipe.lines.select),
                        self.child(program)
                            .arg("select-native-cargo-library")
                            .arg(&product)
                            .arg(log)
                            .stdin(Stdio::inherit()),
                    )
                });
                super::super::save_candidate(
                    pair.map(|(program, library)| (PathBuf::from(program), library)),
                    &mut self.proof_program,
                    &mut self.library,
                )
            }
        }

        struct Receipts<'a, 'b> {
            native: &'a Native<'b>,
            compiler: &'a Compiler,
            candidate: bool,
            mode: ProofMode,
        }

        // verus-boundary 3a29a5660f160b3206e762233e0d1daa655022a435b38f396fe7bd13929dd4b0 Read OS arguments and scratch environment and supply effects to cache_dispatch and split_dispatch.
        pub(super) fn split(
            recipe: &Recipe,
            plan: &Split,
            entry: &Entry<'_>,
            bash_major: &OsStr,
            args: &[OsString],
        ) -> u8 {
            let internal =
                policy::internal_phase(args.len(), args.first().map_or(&[][..], |s| s.as_bytes()));
            let params = if internal { &args[1..] } else { args };
            let phase = policy::phase_name(params.first().map_or(&[][..], |s| s.as_bytes()));
            let scratch = nonempty("CHRONO_NATIVE_SCRATCH");
            let target = nonempty("CARGO_TARGET_DIR");
            super::super::split_dispatch(
                policy::cache_dispatch(
                    internal,
                    scratch.is_some(),
                    phase,
                    params.len() == 1,
                    target.is_some(),
                ),
                || eprintln!("usage: ./check.sh [--native|build|verify]"),
                || {
                    eprintln!(
                        "split native checks need a caller-owned CARGO_TARGET_DIR and a single phase"
                    )
                },
                || {
                    Site(entry, recipe.lines.scratch)
                        .report(1, "CHRONO_NATIVE_SCRATCH: missing native check directory")
                },
                || {
                    Site(entry, recipe.lines.scratch_owner).exec(
                        Command::new("chrono-host-bootstrap")
                            .args([
                                "native-scratch",
                                "run",
                                "/bin/bash",
                                "./check.sh",
                                "--native-in-directory",
                            ])
                            .arg(&params[0]),
                        bash_major,
                    )
                },
                || {
                    let scratch = PathBuf::from(scratch.unwrap());
                    let mut test_git = None;
                    let mut native = Native {
                        entry,
                        recipe,
                        test_git: &mut test_git,
                        bash3: None,
                        target: target.unwrap_or_else(|| scratch.join("cargo").into_os_string()),
                        scratch,
                        library: OsString::new(),
                        proof_program: "chrono-host-bootstrap".into(),
                        exports_active: false,
                        offline: false,
                    };
                    native.split_steps(plan, phase.unwrap())
                },
            )
        }

        struct PhaseRun<'a, 'b> {
            native: &'a mut Native<'b>,
            plan: &'a Split,
        }

        impl Operations<policy::PhaseStep> for PhaseRun<'_, '_> {
            // verus-boundary b57569c9c3a9d0f5974fd588f2fad998ab92a98c34a7114abf7d10916774fd31 Resolve directories and supply native Cargo, link and compiler operations to phase_action.
            fn apply(&mut self, step: policy::PhaseStep) -> u8 {
                let plan = self.plan;
                super::super::phase_action(
                    self,
                    step,
                    |run| {
                        let native = &mut *run.native;
                        Site(native.entry, plan.mkdir)
                            .run(native.child("mkdir").arg("-p").arg(&native.target))
                    },
                    |run| {
                        let native = &mut *run.native;
                        native.target = match fs::canonicalize(&native.target) {
                            Ok(path) if path.is_dir() => path.into_os_string(),
                            result => {
                                let error = result
                                    .err()
                                    .unwrap_or_else(|| io::Error::from_raw_os_error(libc::ENOTDIR));
                                let detail = error.to_string();
                                let reason = detail.split(" (os error ").next().unwrap_or(&detail);
                                return Site(native.entry, plan.physical).builtin(
                                    1,
                                    format_args!(
                                        "cd: {}: {reason}",
                                        native.target.to_string_lossy()
                                    ),
                                );
                            }
                        };

                        0
                    },
                    |run, step| run.native.apply(step),
                    |run| run.native.build(),
                    |run| {
                        execute(
                            &crate::verified_bindings::hosted_setup::check_steps(plan.links.len()),
                            run,
                        )
                    },
                    |run| {
                        let native = &mut *run.native;
                        let mut path = Path::new(&native.target).join("debug").into_os_string();
                        path.push(":");
                        path.push(env::var_os("PATH").unwrap_or_default());
                        Site(native.entry, native.recipe.lines.test).run(
                            native
                                .child("cargo")
                                .args(["test", "--locked", "--manifest-path"])
                                .arg(&native.recipe.tests)
                                .args(["--", "--test-threads=2"])
                                .env("PATH", path),
                        )
                    },
                    |run| run.native.compiler_receipts(&plan.compiler, 0, false),
                )
            }
        }

        impl Operations<usize> for PhaseRun<'_, '_> {
            // verus-boundary f4c4c68d88b854af9b1856e763ed92d77200e1209ef9e59c8b160b8f741bea8f Read native link output through link_observation and apply check_step and link_owner to each link.
            fn apply(&mut self, index: usize) -> u8 {
                let native = &*self.native;
                let plan = self.plan;
                crate::verified_bindings::hosted_setup::check_step(
                    index,
                    || {
                        Site(native.entry, plan.no_run).run(
                            native
                                .child("cargo")
                                .args(["test", "--no-run", "--locked", "--manifest-path"])
                                .arg(&native.recipe.tests),
                        )
                    },
                    |position| {
                        let link = Path::new(&native.target)
                            .join("debug")
                            .join(&plan.links[position]);
                        let mut current = super::super::link_observation(
                            native
                                .child("readlink")
                                .arg(&link)
                                .stdin(Stdio::inherit())
                                .stderr(Stdio::inherit())
                                .output()
                                .map(|out| out.stdout),
                            |error| {
                                Site(native.entry, plan.readlink)
                                    .launch_error(OsStr::new("readlink"), error);
                            },
                        );
                        current.truncate(crate::template::command_path_end(&current));

                        policy::link_owner(&current, plan.owner.as_bytes(), || {
                            Site(native.entry, plan.link)
                                .run(native.child("ln").arg("-s").arg(&plan.owner).arg(link))
                        })
                    },
                )
            }
        }

        impl Native<'_> {
            // verus-boundary e4f5ebc2df12c6e8589f3f4f5b600f67b18962e6e50aa99d2e70a82d1ac0962f Bind the native runner and split recipe to execute with the phase_steps trace.
            fn split_steps(&mut self, plan: &Split, phase: Phase) -> u8 {
                execute(
                    &policy::phase_steps(phase),
                    &mut PhaseRun { native: self, plan },
                )
            }

            // The second pass is admitted only if the first pass succeeded for every root.
            // verus-boundary fb2987ac39caf381e3c42298e8a56d47aa2665929e272679ef8d2317323d3070 Bind decoded roots and native command handles to proof_mode and run_then_collect.
            pub(super) fn compiler_receipts(
                &self,
                compiler: &Compiler,
                native: u8,
                candidate: bool,
            ) -> u8 {
                use super::super::run_then_collect;
                let mut run = Receipts {
                    native: self,
                    compiler,
                    candidate,
                    mode: policy::proof_mode(candidate),
                };
                let mut collect = Receipts {
                    mode: ProofMode::Collect,
                    ..run
                };
                run_then_collect(native, compiler.roots.len(), &mut run, &mut collect)
            }
        }

        impl Operations<usize> for Receipts<'_, '_> {
            // verus-boundary 99486ade3a3b472c1027b3980546bf6fb57d30248e420d6ff3766fe513169a42 Launch the receipt_command and collect_command choices and supply observed statuses to projected and report_receipt.
            fn apply(&mut self, index: usize) -> u8 {
                let native = self.native;
                let compiler = self.compiler;
                let root = &compiler.roots[index];
                let request = policy::receipt(self.mode, self.candidate, root.sources.first());
                let prepare = |command: &str| {
                    let mut program = native.child(&native.proof_program);
                    program
                        .arg(command)
                        .arg(&native.scratch)
                        .arg(&root.operation)
                        .arg(nonempty("VERUS").unwrap_or_else(|| "verus".into()));
                    program
                };
                let code = super::super::receipt_command(
                    request,
                    |command, source| {
                        Site(native.entry, compiler.run).run(prepare(command).arg(source))
                    },
                    |command, project| {
                        let site = Site(native.entry, compiler.collect);
                        let mut program = prepare(command);
                        program
                            .arg(&compiler.version)
                            .arg(&compiler.revision)
                            .args(&root.sources);
                        super::super::collect_command(
                            project,
                            &mut program,
                            |program| match program
                                .stdin(Stdio::inherit())
                                .stderr(Stdio::inherit())
                                .output()
                            {
                                Ok(out) => {
                                    let (status, diagnostic) = policy::projected(
                                        status_code(out.status),
                                        recipe::project(&out.stdout),
                                    );
                                    if let Some(error) = diagnostic {
                                        eprintln!("{error}");
                                    }
                                    status
                                }
                                Err(e) => site.launch_error(program.get_program(), e),
                            },
                            |program| site.run(program),
                        )
                    },
                );
                let Some(code) = code else {
                    return coverage("missing proof source");
                };
                super::super::report_receipt(
                    self.mode,
                    self.candidate,
                    code,
                    || {
                        coverage(&format!("{}: verifier execution failed", root.operation));
                    },
                    || {
                        coverage(&root.operation);
                    },
                    || {
                        coverage(&format!(
                            "{}: required proof execution was not admitted",
                            root.operation
                        ));
                    },
                )
            }
        }
    }

    // verus-boundary 847324bc1e8b45a09bf655c9917d6dcb45e94c82b45634fb3ccb81f66e68b478 Decode shell arguments and recipe fields, supply OS scratch and native operations to component_recipe and run_component.
    pub fn run(
        inner: bool,
        name: &OsStr,
        bash_major: &OsStr,
        recipe_path: &Path,
        args: &[OsString],
    ) -> u8 {
        let (entry, recipe_path, args) = match args {
            [line, builtin, missing, exec_missing, recipe, rest @ ..]
                if recipe_path.as_os_str() == "--bash-messages" =>
            {
                (
                    Entry {
                        name,
                        line,
                        builtin,
                        missing,
                        exec_missing,
                    },
                    Path::new(recipe),
                    rest,
                )
            }
            _ => (
                Entry {
                    name,
                    line: OsStr::new(" line "),
                    builtin: OsStr::new("%s: line %d: "),
                    missing: OsStr::new("command not found"),
                    exec_missing: OsStr::new("%s: not found"),
                },
                recipe_path,
                args,
            ),
        };
        let entry = &entry;
        let selected = if inner {
            Mode::Native
        } else {
            mode(
                args.len(),
                args.first().map_or(&[], |value| value.as_bytes()),
            )
        };
        let decoded: Result<Recipe, String> = fs::read(recipe_path)
            .map_err(|e| e.to_string())
            .and_then(|bytes| serde_json::from_slice(&bytes).map_err(|e| e.to_string()));
        use super::RecipeError;
        let recipe = match super::component_recipe(selected, decoded, Recipe::accepts_managed) {
            Ok(recipe) => recipe,
            Err(RecipeError::Usage) => {
                eprintln!("usage: ./check.sh [--native]");
                return 2;
            }
            Err(RecipeError::Decode(error)) => {
                eprintln!("{}: {error}", recipe_path.display());
                return 1;
            }
            Err(RecipeError::Incompatible) => {
                eprintln!(
                    "{}: incompatible or incomplete managed check",
                    recipe_path.display()
                );
                return 1;
            }
        };
        let split = match &recipe.managed {
            Some(Managed::Split(plan)) => Some(plan),
            _ => None,
        };
        let selected = super::dispatch_mode(
            selected,
            recipe.temporary.is_some(),
            recipe.inner.is_some(),
            inner,
            args.len(),
            split.is_some(),
        );
        super::run_component(
            selected,
            || {
                execute(
                    &local_steps(),
                    &mut Local {
                        entry,
                        bash_major,
                        lines: &recipe.lines,
                        bootstrap: match &recipe.managed {
                            Some(Managed::Bootstrap(plan)) => Some(plan),
                            _ => None,
                        },
                    },
                )
            },
            || {
                if let Some(temporary) = &recipe.temporary {
                    let signals = match Signals::install() {
                        Ok(signals) => signals,
                        Err(error) => {
                            return Site(entry, recipe.lines.scratch_owner).report(1, error);
                        }
                    };
                    let code = super::in_temporary_directory(&mut Directory {
                        test_git: None,
                        recipe: &recipe,
                        entry,
                        temporary,
                        bash3: bash_major == "3",
                        scratch: PathBuf::new(),
                        protection: None,
                    });
                    return signals.finish(code);
                }
                let mut command = Command::new("chrono-host-bootstrap");
                command.args(["native-scratch", "run", "/bin/bash"]);
                if let Some(inner) = &recipe.inner {
                    command.arg(&inner.path);
                } else {
                    command.args(["./check.sh", "--native-in-directory"]);
                }
                Site(entry, recipe.lines.scratch_owner).exec(&mut command, bash_major)
            },
            || {
                let Some(scratch) = nonempty("CHRONO_NATIVE_SCRATCH").map(PathBuf::from) else {
                    let reason = recipe
                        .inner
                        .as_ref()
                        .map_or("missing native check directory", |s| s.missing.as_str());
                    return Site(entry, recipe.lines.scratch)
                        .report(1, format_args!("CHRONO_NATIVE_SCRATCH: {reason}"));
                };
                run_native(&recipe, entry, scratch, None, &mut None)
            },
            || {
                managed::split(
                    &recipe,
                    split.expect("selected split plan"),
                    entry,
                    bash_major,
                    args,
                )
            },
            || eprintln!("usage: ./check.sh [--native]"),
        )
    }
}
