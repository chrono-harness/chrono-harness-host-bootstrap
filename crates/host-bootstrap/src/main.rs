//! 本宿主原生 bootstrap 入口；原操作、两流和所有者阶段均由实际生产者发布。
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{component_check, verified_cargo};
#[cfg(not(verus_keep_ghost))]
use chrono_host_bootstrap::{verified_bindings::component_check, verified_cargo};
use vstd::slice::slice_subrange;

verus! {
pub fn scratch<'a,T,E,R,L,M,U>(args:&'a [T],action:&str,run:R,legacy:L,maintain:M,usage:U)
    -> (out:Result<u8,E>)
    where R:FnOnce(&'a T,&'a [T])->Result<u8,E>,L:FnOnce(&'a T)->Result<u8,E>,
        M:FnOnce(&'a T)->Result<u8,E>,U:FnOnce()->E,
    requires forall|t:&'a T,s:&'a [T]| run.requires((t,s)),
        forall|t:&'a T| legacy.requires((t,)),forall|t:&'a T| maintain.requires((t,)),usage.requires(()),
    ensures if args.len()>=3 && action@=="run"@ {
        exists|s:&[T]| #[trigger] run.ensures((&args@[2],s),out) && s@==args@.skip(3)
    } else if args.len()==3 && action@=="maintain-legacy"@ {legacy.ensures((&args@[2],),out)}
    else if args.len()==3 && action@=="maintain"@ {maintain.ensures((&args@[2],),out)}
    else {out.is_err() && usage.ensures((),out->Err_0)},
{
    if args.len()>=3 && action=="run" {
        return run(&args[2],slice_subrange(args,3,args.len()));
    }
    if args.len()==3 && action=="maintain-legacy" {return legacy(&args[2]);}
    if args.len()==3 && action=="maintain" {return maintain(&args[2]);}
    Err(usage())
}

pub fn cli_exit<E,R:FnOnce(E)>(result:Result<u8,E>,failure:u8,report:R) -> (status:u8)
    requires forall|e:E| report.requires((e,)),
    ensures match result {Ok(c)=>status==c,Err(e)=>status==failure && report.ensures((e,),())},
{
    match result {Ok(c)=>c,Err(e)=>{report(e);failure}}
}

/// A dangling flag has no value. The first complete pair wins.
pub fn flag_root(args:&[&str]) -> (root:Option<usize>)
    ensures match root {
        Some(i)=>0<i<args.len() && args@[i-1]@=="--host-root"@
            && forall|j:int| 0<=j<i-1 ==> args@[j]@!="--host-root"@,
        None=> forall|j:int| 0<=j && j+1<args.len() ==> args@[j]@!="--host-root"@,
    },
{
    let mut i=1usize;
    while i<args.len()
        invariant i>=1,forall|j:int| 0<=j<i-1 ==> args@[j]@!="--host-root"@,
        decreases args.len()-i,
    {
        if args[i-1]=="--host-root" {return Some(i);}
        i+=1;
    }
    None
}

pub fn logging_target<'a>(args:&[&'a str]) -> (out:(Option<usize>,&'a str))
    ensures out.0.is_some() ==> out.0.unwrap()<args.len(),
        ({
            let n=args.len();
            let first=if n>0 {args@[0]} else {""};
            if n==3 && args@[2]@=="produce"@ {out==(Some(0usize),args@[2])}
            else if n==4 && (args@[2]@=="install"@ || args@[2]@=="verify"@) {out==(Some(0usize),args@[2])}
            else if n==3 && (first@=="construct-owner-stage"@ || first@=="compile"@) {out==(Some(1usize),first)}
            else if n==2 {out==(Some(0usize),"bootstrap")}
            else {out.1==first && match out.0 {
                Some(i)=>0<i<n && args@[i-1]@=="--host-root"@
                    && forall|j:int| 0<=j<i-1 ==> args@[j]@!="--host-root"@,
                None=> forall|j:int| 0<=j && j+1<n ==> args@[j]@!="--host-root"@,
            }}
        }),
{
    let first=if args.len()>0 {args[0]} else {""};
    let third=if args.len()>2 {args[2]} else {""};
    match log_host(args.len(),first,third) {
        Some((i,op))=>(Some(i),op),
        None=>(flag_root(args),first),
    }
}

/// Keep OS values opaque except where the protocol requires text.
pub enum Entry<'a,T> {
    Component(bool,&'a T,&'a T,&'a T,&'a [T]),
    Development(&'a T,&'a T,&'a T,Option<&'a T>),
    Scratch, Delegate(&'a T), Setup(&'a T,Option<&'a T>), Installation(&'a T),
    Batch(&'a T,&'a [T]), ComponentTools(&'a T,&'a [T]), Tools(&'a [T]), Link(&'a T,&'a [T]),
    Table(bool), Template(Option<&'a str>), Original, Usage(&'static str), Logged,
}

pub const DEV_USAGE:&str="usage: development-check ENTRY TARGET_REF RUNNER [BASE]";
pub const TABLE_USAGE:&str="expected manager or manager-storage-links";
pub const TEMPLATE_USAGE:&str="usage: prepare-template [--template-repository OWNER/REPO]";
pub const ORIGINAL_USAGE:&str="E_BOOTSTRAP_ORIGINAL: original-report-v1 reads its query from stdin";

pub fn entry<'a,T>(a:&'a [T],name:&str,second:&str,third:Option<&'a str>) -> (r:Entry<'a,T>)
    ensures ({
        let n=a.len();
        if n>=4 && (vstd::utf8::encode_utf8(name@)==b"component-check-v1"@ || vstd::utf8::encode_utf8(name@)==b"component-check-inner-v1"@) {
            match r { Entry::Component(inner,e,b,p,s)=> inner==(vstd::utf8::encode_utf8(name@)!=b"component-check-v1"@)
                && (*e,*b,*p)==(a@[1],a@[2],a@[3]) && s@==a@.skip(4), _=>false }
        } else if n>=4 && name@=="development-check"@ {
            if n>5 { r==Entry::<T>::Usage(DEV_USAGE) }
            else {r==Entry::Development(&a@[1],&a@[2],&a@[3],if n==5 {Some(&a@[4])} else {None})}
        } else if n>0 && name@=="native-scratch"@ { r is Scratch }
        else if n==2 && name@=="ci-hosted-delegate-v1"@ {r==Entry::Delegate(&a@[1])}
        else if n==2 && name@=="ci-hosted-setup-v1"@ {r==Entry::Setup(&a@[1],None)}
        else if n==4 && name@=="ci-hosted-setup-v1"@ && third.is_some() && third.unwrap()@=="--rustup-archive-cache"@ {r==Entry::Setup(&a@[1],Some(&a@[3]))}
        else if n==2 && name@=="check-installation-v1"@ {r==Entry::Installation(&a@[1])}
        else if n>=2 && name@=="ci-install-batch-v1"@ {
            match r {Entry::Batch(p,s)=> *p==a@[1] && s@==a@.skip(2), _=>false}
        } else if n>=2 && name@=="ci-install-component-v1"@ {
            match r {Entry::ComponentTools(p,s)=> *p==a@[1] && s@==a@.skip(2), _=>false}
        } else if n>0 && name@=="ci-install-tools-v1"@ {
            match r {Entry::Tools(s)=> s@==a@.skip(1), _=>false}
        } else if n>=2 && name@=="ci-link-tools-v1"@ {
            match r {Entry::Link(p,s)=> *p==a@[1] && s@==a@.skip(2), _=>false}
        } else if n==2 && name@=="ci-install-table-v1"@ {
            if second@=="manager"@ {r==Entry::<T>::Table(false)}
            else if second@=="manager-storage-links"@ {r==Entry::<T>::Table(true)}
            else {r==Entry::<T>::Usage(TABLE_USAGE)}
        } else if n>0 && name@=="prepare-template"@ {
            if n==1 {r==Entry::<T>::Template(None)}
            else if n==3 && second@=="--template-repository"@ && third.is_some() {r==Entry::<T>::Template(third)}
            else {r==Entry::<T>::Usage(TEMPLATE_USAGE)}
        } else if n>0 && name@=="original-report-v1"@ {
            if n==1 {r is Original} else {r==Entry::<T>::Usage(ORIGINAL_USAGE)}
        } else {r is Logged}
    }),
{
    let n=a.len();
    if n==0 {return Entry::Logged;}
    if n>=4 {
        if let Some(inner)=component_check::component_entry(name.as_bytes(), |inner:bool| -> (b:bool) ensures b==inner {inner}) {
            return Entry::Component(inner,&a[1],&a[2],&a[3],slice_subrange(a,4,n));
        }
        if name=="development-check" {
            if n>5 {return Entry::Usage(DEV_USAGE);}
            return Entry::Development(&a[1],&a[2],&a[3],if n==5 {Some(&a[4])} else {None});
        }
    }
    if name=="native-scratch" {return Entry::Scratch;}
    if n==2 && name=="ci-hosted-delegate-v1" {return Entry::Delegate(&a[1]);}
    if n==2 && name=="ci-hosted-setup-v1" {return Entry::Setup(&a[1],None);}
    if n==4 && name=="ci-hosted-setup-v1" && third==Some("--rustup-archive-cache") {return Entry::Setup(&a[1],Some(&a[3]));}
    if n==2 && name=="check-installation-v1" {return Entry::Installation(&a[1]);}
    if n>=2 && name=="ci-install-batch-v1" {return Entry::Batch(&a[1],slice_subrange(a,2,n));}
    if n>=2 && name=="ci-install-component-v1" {return Entry::ComponentTools(&a[1],slice_subrange(a,2,n));}
    if name=="ci-install-tools-v1" {return Entry::Tools(slice_subrange(a,1,n));}
    if n>=2 && name=="ci-link-tools-v1" {return Entry::Link(&a[1],slice_subrange(a,2,n));}
    if n==2 && name=="ci-install-table-v1" {
        if second=="manager" {return Entry::Table(false);}
        if second=="manager-storage-links" {return Entry::Table(true);}
        return Entry::Usage(TABLE_USAGE);
    }
    if name=="prepare-template" {
        if n==1 {return Entry::Template(None);}
        if n==3 && second=="--template-repository" && third.is_some() {return Entry::Template(third);}
        return Entry::Usage(TEMPLATE_USAGE);
    }
    if name=="original-report-v1" {
        if n!=1 {return Entry::Usage(ORIGINAL_USAGE);}
        return Entry::Original;
    }
    Entry::Logged
}

/// The two prefix selectors take precedence over positional host operations.
pub enum Request<'a> {
    Sources(&'a str,&'a str,&'a [String]),
    Library(&'a str,&'a str),
    Help(bool), Version,
    Cargo(&'a String,&'a String,&'a String,&'a String,&'a [String]),
    Collect(bool,&'a String,&'a String,&'a String,&'a String,&'a String,&'a String,&'a String,&'a String,&'a [String]),
    Replay,
    Prove(&'a String,&'a String,&'a String,&'a String),
    Record(&'a String,&'a String,&'a String,&'a String,&'a String,&'a [String]),
    Check(&'a String,&'a String,&'a String,&'a String,&'a [String]),
    Compile(&'a String,&'a String),
    Download(&'a String,&'a String,&'a String,&'a String,&'a String),
    Produce(&'a String,&'a String),
    Shared(&'a String,&'a String,&'a String,&'a String),
    Bootstrap(&'a String,&'a String,bool),
    Unknown,
}

pub fn request(a:&[String]) -> (r:Request<'_>)
    ensures ({
        let n=a.len();
        let first=if n>0 {a@[0]@} else {""@};
        if n>=3 && first=="check-compiler-sources"@ {
            match r { Request::Sources(k,p,s)=>k@==a@[1]@ && p@==a@[2]@ && s@==a@.skip(3),_=>false }
        } else if n==3 && first=="select-native-cargo-library"@ {
            match r { Request::Library(m,o)=>m@==a@[1]@ && o@==a@[2]@,_=>false }
        } else if n==1 && (first=="--help"@ || first=="--help=zh-CN"@) {
            r==Request::Help(first=="--help=zh-CN"@)
        } else if n==1 && first=="--version"@ { r is Version }
        else if n>=5 && first=="run-cargo-proofs"@ {
            match r { Request::Cargo(d,o,t,w,p)=> (*d,*o,*t,*w)==(a@[1],a@[2],a@[3],a@[4])
                && p@==a@.skip(5), _=>false }
        } else if n>=9 && (first=="collect-cargo-proof"@ || first=="collect-cargo-proof-original"@) {
            match r { Request::Collect(raw,d,o,t,w,p,v,c,m,s)=>
                raw==(first=="collect-cargo-proof-original"@) &&
                (*d,*o,*t,*w)==(a@[1],a@[2],a@[3],a@[4]) &&
                (*p,*v,*c,*m)==(a@[5],a@[6],a@[7],a@[8]) && s@==a@.skip(9), _=>false }
        } else if n==1 && first=="validate-cargo-proof-originals"@ { r is Replay }
        else if n==5 && first=="run-compiler-proof"@ { r==Request::Prove(&a@[1],&a@[2],&a@[3],&a@[4]) }
        else if n>=6 && first=="collect-compiler-proof"@ {
            match r { Request::Record(d,o,t,v,c,s)=> (*d,*o,*t,*v,*c)==(a@[1],a@[2],a@[3],a@[4],a@[5])
                && s@==a@.skip(6), _=>false }
        } else if n>=5 && first=="check-compiler-proof"@ {
            match r { Request::Check(v,c,p,o,s)=> (*v,*c,*p,*o)==(a@[1],a@[2],a@[3],a@[4])
                && s@==a@.skip(5), _=>false }
        } else if n==3 && first=="compile"@ { r==Request::Compile(&a@[1],&a@[2]) }
        else if n==6 && first=="download"@ { r==Request::Download(&a@[1],&a@[2],&a@[3],&a@[4],&a@[5]) }
        else if n==3 && a@[2]@=="produce"@ { r==Request::Produce(&a@[0],&a@[1]) }
        else if n==4 && (a@[2]@=="install"@ || a@[2]@=="verify"@) {
            r==Request::Shared(&a@[0],&a@[1],&a@[2],&a@[3])
        } else if n==3 && first=="construct-owner-stage"@ { r==Request::Bootstrap(&a@[1],&a@[2],true) }
        else if n==2 { r==Request::Bootstrap(&a@[0],&a@[1],false) }
        else { r is Unknown }
    }),
{
    let n=a.len();
    if n==0 {return Request::Unknown;}
    if let Some((k,p,s))=verified_cargo::owner_source_arguments(a) {return Request::Sources(k,p,s);}
    if let Some((m,o))=verified_cargo::native_library_arguments(a) {return Request::Library(m,o);}
    let name=a[0].as_str();
    if n==1 && (name=="--help" || name=="--help=zh-CN") {return Request::Help(name=="--help=zh-CN");}
    if n==1 && name=="--version" {return Request::Version;}
    if n>=5 && name=="run-cargo-proofs" {
        return Request::Cargo(&a[1],&a[2],&a[3],&a[4],slice_subrange(a,5,n));
    }
    let cargo=cargo_command(name);
    if n>=9 && matches!(cargo,CargoCommand::Report|CargoCommand::Original) {
        return Request::Collect(matches!(cargo,CargoCommand::Original),&a[1],&a[2],&a[3],&a[4],
            &a[5],&a[6],&a[7],&a[8],slice_subrange(a,9,n));
    }
    if n==1 && matches!(cargo,CargoCommand::Replay) {return Request::Replay;}
    if n==5 && name=="run-compiler-proof" {return Request::Prove(&a[1],&a[2],&a[3],&a[4]);}
    if n>=6 && name=="collect-compiler-proof" {
        return Request::Record(&a[1],&a[2],&a[3],&a[4],&a[5],slice_subrange(a,6,n));
    }
    if n>=5 && name=="check-compiler-proof" {
        return Request::Check(&a[1],&a[2],&a[3],&a[4],slice_subrange(a,5,n));
    }
    if n==3 && name=="compile" {return Request::Compile(&a[1],&a[2]);}
    if n==6 && name=="download" {return Request::Download(&a[1],&a[2],&a[3],&a[4],&a[5]);}
    if n==3 && a[2].as_str()=="produce" {return Request::Produce(&a[0],&a[1]);}
    if n==4 && (a[2].as_str()=="install" || a[2].as_str()=="verify") {
        return Request::Shared(&a[0],&a[1],&a[2],&a[3]);
    }
    if n==3 && name=="construct-owner-stage" {return Request::Bootstrap(&a[1],&a[2],true);}
    if n==2 {return Request::Bootstrap(&a[0],&a[1],false);}
    Request::Unknown
}

pub fn collect_cargo<B,T,O:FnOnce(B)->T,R:FnOnce(B)->T>(build:B,raw:bool,original:O,report:R)
    -> (out:T)
    requires original.requires((build,)),report.requires((build,)),
    ensures if raw {original.ensures((build,),out)} else {report.ensures((build,),out)},
{
    if raw {original(build)} else {report(build)}
}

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
// verus-boundary 80ebdf8252a8628515d3854aea5cdac29e60388a1719d4263f72cb5590f448fa Decode OS values, bind request variants to platform and compiler APIs, and read or write native streams.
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
    match request(&arguments) {
        Request::Sources(kind, output, sources) => proved_build::check_owner_sources(
            kind,
            Path::new(output),
            sources,
            chrono_host_bootstrap::compiler::compiler,
        )
        .map_err(|error| BuildFailure::from(format!("E_VERUS_COVERAGE: {error}"))),
        Request::Library(manifest, original) => {
            let stem = chrono_host_bootstrap::compiler::native_cargo_library(
                manifest,
                Path::new(original),
            )
            .map_err(|error| BuildFailure::from(format!("E_VERUS_COVERAGE: {error}")))?;
            let mut stdout = std::io::stdout().lock();
            stdout
                .write_all(&stem)
                .and_then(|()| stdout.write_all(b"\n"))
                .map_err(|error| BuildFailure::from(error.to_string()))
        }
        Request::Help(chinese) => {
            let guidance = if chinese {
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
                 chrono-host-bootstrap ci-hosted-setup-v1 PACKAGE_REQUEST [--rustup-archive-cache CACHE_DIR]\n\
                 chrono-host-bootstrap ci-link-tools-v1 MISE TOOL[=FIXED_ENV] ...\n\
                 chrono-host-bootstrap native-scratch run PROGRAM [ARG ...] | maintain SECONDS\n\
                 chrono-host-bootstrap compile HOST CONFIG\n\
                 chrono-host-bootstrap check-compiler-sources native|proof OUTPUT SOURCE...\n\
                 {guidance}"
            )
            .and_then(|()| stdout.flush())
            .map_err(|error| BuildFailure::from(error.to_string()))
        }
        Request::Version => {
            let mut stdout = std::io::stdout().lock();
            writeln!(
                stdout,
                "chrono-host-bootstrap {}",
                env!("CARGO_PKG_VERSION")
            )
            .and_then(|()| stdout.flush())
            .map_err(|error| BuildFailure::from(error.to_string()))
        }
        Request::Cargo(directory, operation, tool, workspace, packages) => {
            let root = std::env::current_dir().map_err(|e| BuildFailure::from(e.to_string()))?;
            chrono_host_bootstrap::cargo_proofs::Build::new(
                &root, directory, operation, tool, workspace,
            )
            .and_then(|build| build.run(packages, &environment))
            .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")))
        }
        Request::Collect(
            raw,
            directory,
            operation,
            tool,
            workspace,
            package,
            version,
            commit,
            manifest,
            sources,
        ) => {
            let root = std::env::current_dir().map_err(|e| BuildFailure::from(e.to_string()))?;
            let contract = chrono_host_bootstrap::compiler::OutputContract {
                version: version.clone(),
                commit: commit.clone(),
            };
            let report = chrono_host_bootstrap::cargo_proofs::Build::new(
                &root, directory, operation, tool, workspace,
            )
            .and_then(|build| {
                collect_cargo(
                    build,
                    raw,
                    |build| build.collect_original(package, &contract, manifest, sources),
                    |build| build.collect(package, &contract, manifest, sources),
                )
            })
            .map_err(|e| BuildFailure::from(format!("E_VERUS_COVERAGE: {e}")))?;
            std::io::stdout()
                .lock()
                .write_all(report.as_bytes())
                .map_err(|e| BuildFailure::from(e.to_string()))
        }
        Request::Replay => chrono_host_bootstrap::report_query::serve(
            chrono_bulk::Receiver::from_env(
                "validate-cargo-proof-originals",
                chrono_bulk::MAX_BYTES,
                chrono_bulk::MAX_BYTES,
            ),
            std::io::stdin().lock(),
            std::io::stdout().lock(),
            |input| {
                let archive: chrono_host_bootstrap::cargo_proofs::Replay =
                    serde_json::from_reader(input).map_err(|e| e.to_string())?;
                archive
                    .validate(chrono_host_bootstrap::compiler::proof_rows)
                    .map_err(|e| format!("E_VERUS_COVERAGE: {e}"))
            },
        )
        .map_err(BuildFailure::from),
        Request::Prove(directory, operation, verifier, source) => {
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
        Request::Record(directory, operation, verifier, version, commit, sources) => {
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
        Request::Check(version, commit, report, output, sources) => {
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
        Request::Compile(host, config) => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            proved_build::build(
                &root,
                config,
                &environment,
                &mut std::io::stdout(),
                &mut std::io::stderr(),
            )
        }
        Request::Download(host, checksum, curl, headers, url) => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            let archive =
                download::prepare(&root, checksum, Path::new(curl), headers, url, &environment)?;
            println!(
                "{}",
                serde_json::to_string(&archive).map_err(|error| error.to_string())?
            );
            Ok(())
        }
        Request::Produce(host, config) => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            shared::Shared::read(&root, config, &native)?.produce(&root, &environment, &native)
        }
        Request::Shared(host, config, command, selected) => {
            let root = std::fs::canonicalize(Path::new(host)).map_err(|error| error.to_string())?;
            let shared = shared::Shared::read(&root, config, &native)?;
            shared_command(
                command,
                || shared.install(&root, &environment, &native, selected),
                || shared.verify(&root, &environment, &native, selected),
                || BuildFailure::from("unknown native bootstrap command or arguments"),
            )
        }
        Request::Bootstrap(host, config, stage) => bootstrap(host, config, stage),
        Request::Unknown => Err("unknown native bootstrap command or arguments".into()),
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
// verus-boundary fb430de41930b8edd5bd9990842e94914918e3c862722bdbbc4b29242f2a733e Supply the metadata observation, child pipes, JSON events and wait status to dispatch_logging, with_log, write_events and diagnostic_exit.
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
                .env_remove(chrono_bulk::ENV)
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
// verus-boundary a3a72c9db2180bd9f39be3983e76fc9f0335907d5888d0aa6a1231e7fe746d45 Supply OS values to entry, scratch and logging_target, invoke the selected native operation and bind its streams and exit code.
fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    use chrono_host_bootstrap::{
        native_scratch, template,
        verified_bindings::{ci_batch, development, hosted_setup},
    };
    let text = |i: usize| arguments.get(i).and_then(|arg| arg.to_str());
    let second = text(1).unwrap_or("");
    let print_error = |message: String| eprintln!("{message}");
    let code = match entry(&arguments, text(0).unwrap_or(""), second, text(2)) {
        Entry::Component(inner, entry, bash_major, recipe, rest) => {
            component_check::command::run(inner, entry, bash_major, Path::new(recipe), rest)
        }
        Entry::Development(entry, target, runner, base) => cli_exit(
            development::run(entry, target, runner, base.map(|v| v.as_os_str())).map(|()| 0),
            1,
            |error| eprintln!("development check: {error}"),
        ),
        Entry::Scratch => {
            let result = (|| -> std::io::Result<u8> {
                let root = std::env::current_dir()?.canonicalize()?;
                let git = std::ffi::OsStr::new("git");
                scratch(
                    &arguments,
                    second,
                    |program, args| native_scratch::run(&root, program, args, git),
                    |seconds| native_scratch::legacy_cli(&root, seconds, git),
                    |seconds| {
                        let seconds = seconds
                            .to_str()
                            .and_then(|v| v.parse().ok())
                            .ok_or_else(|| std::io::Error::other("invalid retention seconds"))?;
                        let removed =
                            chrono_host_bootstrap::native_scratch::maintain(&root, seconds, git)?;
                        println!("native check directories removed: {removed}");
                        Ok(0)
                    },
                    || {
                        std::io::Error::other(
                            "usage: native-scratch run PROGRAM [ARG ...] | maintain SECONDS | maintain-legacy SECONDS",
                        )
                    },
                )
            })();
            cli_exit(result, 2, |error| eprintln!("native scratch: {error}"))
        }
        Entry::Delegate(script) => hosted_setup::delegate(Path::new(script)),
        Entry::Setup(request, cache) => {
            hosted_setup::bootstrap(Path::new(request), cache.map(Path::new))
        }
        Entry::Installation(request) => hosted_setup::check(Path::new(request)),
        Entry::Batch(request, flags) => {
            cli_exit(ci_batch::install(Path::new(request), flags), 1, print_error)
        }
        Entry::ComponentTools(request, tools) => cli_exit(
            template::ci_install_component(Path::new(request), tools),
            1,
            print_error,
        ),
        Entry::Tools(tools) => cli_exit(template::ci_install_tools(tools), 1, print_error),
        Entry::Link(manager, tools) => cli_exit(
            template::ci_link_tools(manager, tools, false),
            1,
            print_error,
        ),
        Entry::Table(check_storage_and_links) => {
            print!("{}", template::ci_install_table(check_storage_and_links));
            0
        }
        Entry::Template(repository) => cli_exit(
            template::run(repository).map(|message| {
                println!("{message}");
                0
            }),
            2,
            |error| eprintln!("E_BOOTSTRAP_TEMPLATE: {error}"),
        ),
        Entry::Usage(message) => {
            eprintln!("{message}");
            2
        }
        Entry::Original => {
            let read = || -> Result<(), String> {
                let root = std::env::current_dir().map_err(|e| e.to_string())?;
                let mut environment: chrono_host_bootstrap::bindings::Environment =
                    std::env::vars_os().collect();
                environment.remove(std::ffi::OsStr::new(chrono_bulk::ENV));
                chrono_host_bootstrap::report_query::serve(
                    chrono_bulk::Receiver::from_env(
                        "original-report-v1",
                        chrono_bulk::MAX_BYTES,
                        chrono_bulk::MAX_BYTES,
                    ),
                    std::io::stdin().lock(),
                    std::io::stdout().lock(),
                    |input| chrono_host_bootstrap::report_query::read(&root, &environment, input),
                )
            };
            cli_exit(read().map(|()| 0), 2, |error| {
                eprintln!("E_BOOTSTRAP_ORIGINAL: {error}")
            })
        }
        Entry::Logged => {
            let words: Vec<_> = arguments
                .iter()
                .map(|arg| arg.to_str().unwrap_or(""))
                .collect();
            let (index, operation) = logging_target(&words);
            let root = index
                .map(|i| Path::new(&arguments[i]))
                .unwrap_or(Path::new("."));
            cli_exit(logged(root, operation), 2, print_error)
        }
    };
    code.into()
}
