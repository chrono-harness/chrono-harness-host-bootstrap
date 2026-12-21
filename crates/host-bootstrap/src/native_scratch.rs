//! One lease covers the private compilation directory and the entire native process.
#[cfg(verus_keep_ghost)]
#[path = "native_policy.rs"]
mod native_policy;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::native_policy;
use vstd::prelude::*;

verus! {
pub fn decimal_value<F:FnOnce()->Option<u8>>(code:u32,unicode:F) -> (out:Option<u8>)
    requires unicode.requires(()),
    ensures if 48<=code<=57 {out==Some((code-48) as u8)} else {unicode.ensures((),out)},
{
    if 48<=code && code<=57 {Some((code-48) as u8)} else {unicode()}
}

pub fn help_requested(option:&str,tail:Option<&[u8]>) -> (help:bool)
    ensures help==(option@=="-h"@ || option@=="--h"@ || option@=="--he"@ ||
        option@=="--hel"@ || option@=="--help"@ || match tail {
            None=>false,
            Some(s)=>s.len()>0 && forall|j:int| 0<=j<s.len() ==> s@[j]==104,
        }),
{
    if option=="-h" || option=="--h" || option=="--he" || option=="--hel" || option=="--help" {
        return true;
    }
    let Some(bytes)=tail else {return false;};
    let mut i=0;
    while i<bytes.len()
        invariant i<=bytes.len(),forall|j:int| 0<=j<i ==> bytes@[j]==104,
            tail==Some(bytes),option@!="-h"@,option@!="--h"@,option@!="--he"@,
            option@!="--hel"@,option@!="--help"@,
        decreases bytes.len()-i,
    {
        if bytes[i]!=104 {return false;}
        i+=1;
    }
    bytes.len()>0
}

pub fn negative_shape(nonempty:bool,integer:bool,fraction:Option<(bool,bool,bool)>) -> (number:bool)
    ensures number==(nonempty && (integer || fraction==Some((true,true,true)))),
{
    if !nonempty {return false;}
    if integer {return true;}
    match fraction {Some((whole,present,digits))=>whole && present && digits,None=>false}
}

pub fn digit_bound(configured:Option<usize>,linux:bool) -> (bound:usize)
    ensures bound==match configured {Some(v)=>v,None=>if linux {4300usize} else {0usize}},
{
    match configured {Some(n)=>n,None=>if linux {4300} else {0}}
}

pub fn legacy_exit<E,F:FnOnce()>(completed:Result<bool,E>,overflow:F) -> (out:Result<u8,E>)
    requires overflow.requires(()),
    ensures match completed {
        Err(e)=>out==Err(e),Ok(true)=>out==Ok(0u8),Ok(false)=>out==Ok(1u8) && overflow.ensures((),()),
    },
{
    if completed? {return Ok(0);}
    overflow();
    Ok(1)
}

pub fn sweep_window<H,E,S:FnOnce(H,u64)->Result<bool,E>>(held:Option<H>,seconds:Option<u64>,sweep:S)
    -> (out:Result<bool,E>)
    requires forall|h:H,n:u64| sweep.requires((h,n)),
    ensures match held {
        None=>out==Ok(true),
        Some(h)=>match seconds {None=>out==Ok(false),Some(n)=>sweep.ensures((h,n),out)},
    },
{
    let Some(h)=held else {return Ok(true);};
    let Some(n)=seconds else {return Ok(false);};
    sweep(h,n)
}

pub fn legacy_removal<E,D,F,W>(eligible:Result<bool,E>,failures:&mut Vec<String>,dispose:D,describe:F,emit:W)
    -> (out:Result<(),E>)
    where D:FnOnce()->Result<bool,E>,F:FnOnce(E)->String,W:FnOnce()->Result<(),E>,
    requires dispose.requires(()),forall|e:E| describe.requires((e,)),emit.requires(()),
    ensures match eligible {
        Err(e)=>out==Err(e) && final(failures)@==old(failures)@,
        Ok(false)=>out==Ok(()) && final(failures)@==old(failures)@,
        Ok(true)=>(final(failures)@==old(failures)@ && (
            (dispose.ensures((),Ok::<bool,E>(false)) && out==Ok(())) ||
            (dispose.ensures((),Ok::<bool,E>(true)) && emit.ensures((),out)))) ||
            (exists|e:E| #[trigger] dispose.ensures((),Err::<bool,E>(e)) &&
                out==Ok(()) && final(failures)@==old(failures)@.push(final(failures)@.last())
                && describe.ensures((e,),final(failures)@.last())),
    },
{
    if !eligible? {return Ok(());}
    match dispose() {
        Err(e)=>{failures.push(describe(e));Ok(())},
        Ok(false)=>Ok(()),
        Ok(true)=>emit(),
    }
}
pub fn duplicate_result<E,F:FnOnce()->E>(fd:i32,error:F) -> (out:Result<i32,E>)
    requires error.requires(()),
    ensures if fd<0 {out.is_err() && error.ensures((),out->Err_0)} else {out==Ok(fd)},
{
    if fd<0 {Err(error())} else {Ok(fd)}
}

pub fn directory_age<T,E,I,S,A>(directory:bool,initial:I,scan:S,elapsed:A) -> (out:Result<Option<u64>,E>)
    where I:FnOnce()->Result<T,E>,S:FnOnce(T)->Result<Option<T>,E>,A:FnOnce(T)->Option<u64>,
    requires initial.requires(()),forall|t:T| scan.requires((t,)),forall|t:T| elapsed.requires((t,)),
    ensures if !directory {out==Ok(None)} else {
        (out.is_err() && initial.ensures((),Err::<T,E>(out->Err_0))) ||
        exists|start:T| #[trigger] initial.ensures((),Ok::<T,E>(start)) && (
            (out.is_err() && scan.ensures((start,),Err::<Option<T>,E>(out->Err_0))) ||
            (out==Ok(None) && scan.ensures((start,),Ok::<Option<T>,E>(None))) ||
            (exists|latest:T| #[trigger] scan.ensures((start,),Ok::<Option<T>,E>(Some(latest))) &&
                out.is_ok() && elapsed.ensures((latest,),out->Ok_0)))
    },
{
    if !directory {return Ok(None);}
    let start=initial()?;
    match scan(start)? {
        None=>Ok(None),
        Some(latest)=>Ok(elapsed(latest)),
    }
}

pub fn next_member<D,T,E>(stack:&mut Vec<D>,entry:Option<Result<T,E>>) -> (out:Result<Option<T>,E>)
    requires old(stack).len()>0,
    ensures match entry {
        None=>out==Ok(None) && final(stack)@==old(stack)@.drop_last(),
        Some(Err(e))=>out==Err(e) && final(stack)@==old(stack)@,
        Some(Ok(member))=>out==Ok(Some(member)) && final(stack)@==old(stack)@,
    },
{
    match entry {
        None=>{stack.pop();Ok(None)}
        Some(r)=>Ok(Some(r?)),
    }
}

pub fn check_prefixes<E,F:Fn(usize)->Result<bool,E>>(count:usize,open:F)
    -> (out:(Result<(),E>,Ghost<usize>))
    requires forall|i:usize| i<count ==> open.requires((i,)),
    ensures out.1@<=count,
        forall|j:usize| j<out.1@ ==> open.ensures((j,),Ok::<bool,E>(true)),
        if out.1@==count {out.0==Ok(())} else {match out.0 {
            Ok(())=>open.ensures((out.1@,),Ok::<bool,E>(false)),
            Err(e)=>open.ensures((out.1@,),Err::<bool,E>(e)),
        }},
{
    let mut i=0;
    while i<count
        invariant i<=count,forall|j:usize| j<count ==> open.requires((j,)),
            forall|j:usize| j<i ==> open.ensures((j,),Ok::<bool,E>(true)),
        decreases count-i,
    {
        match open(i) {
            Ok(true)=>i+=1,
            Ok(false)=>return (Ok(()),Ghost(i)),
            Err(e)=>return (Err(e),Ghost(i)),
        }
    }
    (Ok(()),Ghost(i))
}

pub fn try_exclusive<L,E>(lease:L,status:Result<(),Option<E>>) -> (out:Result<Option<L>,E>)
    ensures out==match status {Ok(())=>Ok(Some(lease)),Err(None)=>Ok(None),Err(Some(e))=>Err(e)},
{
    match status {Ok(())=>Ok(Some(lease)),Err(None)=>Ok(None),Err(Some(e))=>Err(e)}
}

pub fn publish_claim<L,E,M,U,I>(claimed:Result<L,E>,marker:M,unlock:U,inherit:I) -> (out:Result<L,E>)
    where M:FnOnce(&L)->Result<(),E>,U:FnOnce()->Result<(),E>,I:FnOnce(&L)->Result<(),E>,
    requires forall|l:&L| marker.requires((l,)),unlock.requires(()),forall|l:&L| inherit.requires((l,)),
    ensures match claimed {
        Err(e)=>out==Err(e),
        Ok(l)=>(out.is_err() && marker.ensures((&l,),Err::<(),E>(out->Err_0))) ||
            (marker.ensures((&l,),Ok::<(),E>(())) && (
                (out.is_err() && unlock.ensures((),Err::<(),E>(out->Err_0))) ||
                (unlock.ensures((),Ok::<(),E>(())) && match out {
                    Ok(lease)=>lease==l && inherit.ensures((&l,),Ok::<(),E>(())),
                    Err(e)=>inherit.ensures((&l,),Err::<(),E>(e)),
                }))),
    },
{
    let lease=claimed?;
    marker(&lease)?;
    unlock()?;
    inherit(&lease)?;
    Ok(lease)
}

/// The matching exclusive handle remains live across the removal callback.
pub fn remove_current<L,E,C,R>(exclusive:Result<Option<L>,E>,compare:C,changed:E,remove:R)
    -> (out:Result<u8,E>)
    where C:FnOnce(&L)->Result<bool,E>,R:FnOnce()->u8,
    requires forall|l:&L| compare.requires((l,)),remove.requires(()),
    ensures match exclusive {
        Err(e)=>out==Err(e),
        Ok(None)=>out==Ok(0u8),
        Ok(Some(lease))=>(out.is_err() && compare.ensures((&lease,),Err::<bool,E>(out->Err_0)))
            || (out==Err(changed) && compare.ensures((&lease,),Ok::<bool,E>(false)))
            || (compare.ensures((&lease,),Ok::<bool,E>(true)) && out.is_ok() && remove.ensures((),out->Ok_0)),
    },
{
    let lease=match exclusive? {None=>return Ok(0),Some(l)=>l};
    let same=compare(&lease)?;
    release_checked(Ok(Some(same)),changed,remove)
}

#[derive(Debug,PartialEq,Eq)]
pub enum Argument<T>{Help,Unexpected(T),Missing,Seconds}

pub fn maintenance_argument<T,F:FnOnce()->bool>(help:bool,inline:Option<T>,tail:Option<T>,separator:bool,
    option:bool,negative:F) -> (out:Argument<T>)
    requires negative.requires(()),
    ensures if help {out==match inline {Some(t)=>Argument::Unexpected(t),None=>Argument::Help}}
        else if tail.is_some() {out==Argument::Unexpected(tail.unwrap())}
        else if separator {out==Argument::Missing}
        else if option { (out==Argument::Missing && negative.ensures((),false))
            || (out==Argument::Seconds && negative.ensures((),true)) }
        else {out==Argument::Seconds},
{
    if help { return match inline { Some(value)=>Argument::Unexpected(value),None=>Argument::Help }; }
    if let Some(value)=tail {return Argument::Unexpected(value);}
    if separator || (option && !negative()) {Argument::Missing} else {Argument::Seconds}
}


#[derive(Debug,PartialEq,Eq)]
pub enum Retention { Invalid, NonPositive, Sweep(Option<u64>) }

pub fn limited_magnitude<F:FnOnce()->Option<u64>>(count:usize,limit:usize,parse:F) -> (value:Option<u64>)
    requires parse.requires(()),
    ensures if limit>0 && count>limit {value.is_none()} else {parse.ensures((),value)},
{
    if limit>0 && count>limit {None} else {parse()}
}

pub fn retention<F:FnOnce()->bool>(parsed:Option<u64>,negative:bool,count:usize,finite:F)
    -> (out:Retention)
    requires finite.requires(()),
    ensures (out is Invalid)==parsed.is_none(),
        (out is NonPositive)==(parsed.is_some() && (negative || parsed==Some(0u64))),
        out is Sweep ==> parsed.is_some() && parsed.unwrap()>0 && !negative
            && if count<309 {out->Sweep_0==parsed}
            else {(out->Sweep_0==parsed && finite.ensures((),true))
                || (out->Sweep_0.is_none() && finite.ensures((),false))},
{
    let Some(value)=parsed else {return Retention::Invalid;};
    if negative || value==0 {return Retention::NonPositive;}
    if count<309 || finite() {Retention::Sweep(Some(value))} else {Retention::Sweep(None)}
}

pub fn decimal_digit<F:Fn(u32)->bool>(ch:u32,decimal:F) -> (out:(Option<u8>,Ghost<u32>))
    requires forall|c:u32| c<=ch ==> decimal.requires((c,)),
    ensures out.0.is_none() ==> decimal.ensures((ch,),false),
        out.0.is_some() ==> out.0.unwrap()<10 && out.1@<=ch
            && out.0.unwrap() as int == (ch-out.1@)%10
            && (out.1@==0 || decimal.ensures((((out.1@-1) as u32),),false))
            && forall|i:u32| out.1@<=i<=ch ==> decimal.ensures((i,),true),
{
    if !decimal(ch) {return (None,Ghost(ch));}
    let mut start=ch;
    while start>0
        invariant start<=ch,forall|c:u32| c<=ch ==> decimal.requires((c,)),
            forall|i:u32| start<=i<=ch ==> decimal.ensures((i,),true),
        decreases start,
    {
        if !decimal(start-1) {return (Some(((ch-start)%10) as u8),Ghost(start));}
        start-=1;
    }
    (Some(((ch-start)%10) as u8),Ghost(start))
}

pub fn allow_maintenance<M,T,P,E,L,B,G>(seconds:Option<u64>,invalid:E,lock:L,business:B,git:G)
    -> (out:Result<Option<(M,T,P)>,E>)
    where L:FnOnce()->Result<M,E>,B:FnOnce()->Result<Option<T>,E>,G:FnOnce()->Result<P,E>,
    requires lock.requires(()),business.requires(()),git.requires(()),
    ensures if seconds==Some(0u64) {out==Err(invalid)}
        else {match out {
            Ok(Some((m,t,p)))=>lock.ensures((),Ok::<M,E>(m)) && business.ensures((),Ok::<Option<T>,E>(Some(t)))
                && git.ensures((),Ok::<P,E>(p)),
            Ok(None)=>(exists|m:M| #[trigger] lock.ensures((),Ok::<M,E>(m))) && business.ensures((),Ok::<Option<T>,E>(None)),
            Err(e)=>lock.ensures((),Err::<M,E>(e)) ||
                ((exists|m:M| #[trigger] lock.ensures((),Ok::<M,E>(m))) &&
                (business.ensures((),Err::<Option<T>,E>(e)) ||
                ((exists|t:T| #[trigger] business.ensures((),Ok::<Option<T>,E>(Some(t)))) && git.ensures((),Err::<P,E>(e))))),
        }},
{
    if let Some(0)=seconds {return Err(invalid);}
    let machine=lock()?;
    let dir=business()?;
    let Some(held)=dir else { return Ok(None); };
    assert(business.ensures((),Ok::<Option<T>,E>(Some(held))));
    Ok(Some((machine,held,git()?)))
}

pub fn descriptor(raw:Option<i32>) -> (fd:Option<i32>)
    ensures fd==match raw {Some(n) if n>=3=>Some(n),_=>None},
{
    match raw {Some(n) if n>=3=>Some(n),_=>None}
}

#[verifier::prophetic]
pub open spec fn unrelated<T,E,F:Fn(usize)->Result<Option<T>,E>>(inspect:F,i:usize) -> bool {
    inspect.ensures((i,),Ok::<Option<T>,E>(None))
}

pub fn choose_lock<T,E,F,G>(count:usize,inspect:F,root:G) -> (out:(Result<T,E>,Ghost<usize>))
    where F:Fn(usize)->Result<Option<T>,E>,G:FnOnce()->Result<T,E>,
    requires forall|i:usize| i<count ==> inspect.requires((i,)), root.requires(()),
    ensures out.1@<=count, forall|j:usize| j<out.1@ ==> unrelated(inspect,j),
        if out.1@==count {root.ensures((),out.0)}
        else { match out.0 {
            Ok(file)=>inspect.ensures((out.1@,),Ok::<Option<T>,E>(Some(file))),
            Err(e)=>inspect.ensures((out.1@,),Err::<Option<T>,E>(e)),
        }},
{
    let mut i=0;
    while i<count
        invariant i<=count, forall|j:usize| j<count ==> inspect.requires((j,)),
            forall|j:usize| j<i ==> unrelated(inspect,j),
        decreases count-i,
    {
        match inspect(i) {
            Err(e)=>return (Err(e),Ghost(i)),
            Ok(Some(file))=>return (Ok(file),Ghost(i)),
            Ok(None)=>(),
        }
        i+=1;
    }
    (root(),Ghost(i))
}

pub fn inherited_lock<T,E,L:FnOnce(&T)->Result<(),E>>(file:T,same:bool,lock:L) -> (out:Result<Option<T>,E>)
    requires lock.requires((&file,)),
    ensures if same {
        match out {
            Err(e)=>lock.ensures((&file,),Err::<(),E>(e)),
            Ok(saved)=>saved==Some(file) && lock.ensures((&file,),Ok::<(),E>(())),
        }
    } else { out==Ok(None) },
{
    if !same { return Ok(None); }
    lock(&file)?;
    Ok(Some(file))
}

pub fn tracked_entry<T,E,F:FnOnce()->E>(name:Option<T>,invalid:F) -> (out:Result<T,E>)
    requires invalid.requires(()),
    ensures match name { Some(first)=>out==Ok(first),None=>out.is_err() && invalid.ensures((),out->Err_0) },
{
    match name {Some(first)=>Ok(first),None=>Err(invalid())}
}

pub fn sweep_result<E>(generated:bool,protected:bool,dispose:impl FnOnce()->Result<bool,E>)
    -> (out:Result<bool,E>)
    requires dispose.requires(()),
    ensures if generated && !protected {dispose.ensures((),out)} else {out==Ok(false)},
{
    if native_policy::candidate(generated,protected) {dispose()} else {Ok(false)}
}

pub fn next_removed(removed:usize,success:bool) -> (out:Option<usize>)
    ensures match out {
        Some(n)=> n as int == removed as int + if success {1int} else {0int},
        None=>success && removed==usize::MAX,
    },
{
    if !success {Some(removed)} else {removed.checked_add(1)}
}

pub fn sweep_count<T,E,F:FnOnce()->E>(removed:T,failures:usize,report:F) -> (out:Result<T,E>)
    requires report.requires(()),
    ensures if failures==0 {out==Ok(removed)} else {out.is_err() && report.ensures((),out->Err_0)},
{
    if failures==0 {Ok(removed)} else {Err(report())}
}

#[derive(Debug,PartialEq,Eq)]
pub enum Visit { Reject, Descend, Leaf }

pub fn visit(same_device:bool,git:bool,directory:bool,file:bool,link:bool) -> (step:Visit)
    ensures (step is Reject)==(!same_device || git || (!directory && !file && !link)),
        (step is Descend)==(same_device && !git && directory),
        (step is Leaf)==(same_device && !git && !directory && (file || link)),
{
    if !same_device || git { Visit::Reject }
    else if directory { Visit::Descend }
    else if file || link { Visit::Leaf } else { Visit::Reject }
}

pub fn entry_time<T,E,F:FnOnce()->Result<T,E>>(same:bool,git:bool,read:F) -> (out:Result<Option<T>,E>)
    requires read.requires(()),
    ensures match out {
        Ok(None)=>!same || git,
        Ok(Some(t))=>same && !git && read.ensures((),Ok::<T,E>(t)),
        Err(e)=>same && !git && read.ensures((),Err::<T,E>(e)),
    },
{
    if !same || git { return Ok(None); }
    Ok(Some(read()?))
}

pub fn component_root<F:Fn(&'static str)->bool>(matches:F) -> (root:Option<&'static str>)
    requires forall|name:&'static str| matches.requires((name,)),
    ensures match root {
        Some(path)=>matches.ensures((path,),true) && (path@==".chrono-harness/state/native-check"@
            || (path@==".chrono-harness/native-check"@ && matches.ensures((".chrono-harness/state/native-check",),false))),
        None=>matches.ensures((".chrono-harness/state/native-check",),false) &&
            matches.ensures((".chrono-harness/native-check",),false),
    },
{
    let state=".chrono-harness/state/native-check";
    let private=".chrono-harness/native-check";
    if matches(state) { Some(state) } else if matches(private) { Some(private) } else { None }
}

pub fn open_component<T,E,F:FnOnce()->Result<T,E>>(creation:Result<(),(bool,E)>,open:F)
    -> (out:Result<T,E>)
    requires open.requires(()),
    ensures match creation { Err((false,e))=>out==Err(e),_=>open.ensures((),out) },
{
    if let Err((false,e))=creation { return Err(e); }
    open()
}

pub fn optional_path<T,E>(observed: Result<T,(bool,E)>) -> (out: Result<Option<T>,E>)
    ensures out == match observed {
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
        Ok(t) => Ok(Some(t)),
    },
{
    match observed {
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
        Ok(t) => Ok(Some(t)),
    }
}

pub fn ensure_component<T,E,C,F>(create: bool, make: C, open: F) -> (out: Result<T,E>)
    where C: FnOnce() -> Result<(),(bool,E)>, F: FnOnce() -> Result<T,E>,
    requires make.requires(()), open.requires(()),
    ensures if !create { open.ensures((),out) } else {
        exists|created:Result<(),(bool,E)>| #[trigger] make.ensures((),created) &&
            match created { Err((false,e)) => out == Err(e), _ => open.ensures((),out) }
    },
{
    let creation = if create { make() } else { Ok(()) };
    open_component(creation, open)
}

pub fn cleanup_existing<T,E,G,D>(present: bool, git: G, dispose: D) -> (out: Result<(),E>)
    where G: FnOnce() -> Result<T,E>, D: FnOnce(T) -> Result<bool,E>,
    requires git.requires(()), forall|paths:T| dispose.requires((paths,)),
    ensures if !present { out == Ok(()) } else {
        (out.is_err() && git.ensures((),Err::<T,E>(out->Err_0))) ||
        (exists|paths:T| #[trigger] git.ensures((),Ok::<T,E>(paths)) &&
            match out {
                Err(e) => dispose.ensures((paths,),Err::<bool,E>(e)),
                Ok(()) => exists|removed:bool| #[trigger] dispose.ensures((paths,),Ok::<bool,E>(removed)),
            })
    },
{
    if present { dispose(git()?)?; }
    Ok(())
}

pub fn check_tracked_name<T,E,F: FnOnce() -> E>(empty: bool, first: Option<T>, invalid: F)
    -> (out: Result<Option<T>,E>)
    requires invalid.requires(()),
    ensures if empty { out == Ok(None) }
        else if first.is_none() { out.is_err() && invalid.ensures((),out->Err_0) }
        else { out == Ok(first) },
{
    if empty { return Ok(None); }
    Ok(Some(tracked_entry(first,invalid)?))
}

pub fn remove_entry<E,D:FnOnce()->Result<(),E>,F:FnOnce()->Result<(),E>>(
    directory:bool,tree:D,file:F) -> (out:Result<(),E>)
    requires tree.requires(()),file.requires(()),
    ensures directory ==> tree.ensures((),out), !directory ==> file.ensures((),out),
{
    if directory { tree() } else { file() }
}

/// The marker must survive every payload deletion, even when an entry fails.
pub fn remove_member<E, K, D, F>(
    name: Option<&str>, marker: &str, kind: K, tree: D, file: F,
) -> (out: Result<(), E>)
    where K: FnOnce() -> Result<bool,E>, D: FnOnce() -> Result<(),E>, F: FnOnce() -> Result<(),E>,
    requires kind.requires(()), tree.requires(()), file.requires(()),
    ensures if name.is_some() && name->Some_0@ == marker@ {
        out == Ok(())
    } else {
        (out.is_err() && kind.ensures((),Err::<bool,E>(out->Err_0))) ||
        (kind.ensures((),Ok::<bool,E>(true)) && tree.ensures((),out)) ||
        (kind.ensures((),Ok::<bool,E>(false)) && file.ensures((),out))
    },
{
    if let Some(text) = name {
        if text == marker { return Ok(()); }
    }
    remove_entry(kind()?, tree, file)
}

pub fn remove_marker<E, F: FnOnce() -> Result<(),E>>(present: bool, remove: F)
    -> (out: Result<(),E>)
    requires remove.requires(()),
    ensures if present { remove.ensures((),out) } else { out == Ok(()) },
{
    if present { remove() } else { Ok(()) }
}

/// An unreadable or protected subtree must never contribute an idle timestamp.
pub fn inspect_member<T, D, E, M, A, R>(
    pending: &mut Vec<D>, latest: T, same: bool, git: bool, directory: bool,
    file: bool, link: bool, modified: M, later: A, open: R,
) -> (out: Result<Option<T>,E>)
    where M: FnOnce() -> Result<T,E>, A: FnOnce(&T,&T) -> bool, R: FnOnce() -> Result<D,E>,
    requires modified.requires(()), open.requires(()),
        forall|a:&T,b:&T| later.requires((a,b)),
    ensures ({
        let before = old(pending)@;
        let after = final(pending)@;
        if !same || git {
            after == before && out == Ok(None)
        } else {
            (after == before && out.is_err() && modified.ensures((),Err::<T,E>(out->Err_0))) ||
            (exists|t:T| #[trigger] modified.ensures((),Ok::<T,E>(t)) && (
                if !directory && !file && !link { after == before && out == Ok(None) }
                else if directory && out.is_err() {
                    after == before && open.ensures((),Err::<D,E>(out->Err_0))
                } else {
                    ((later.ensures((&latest,&t),true) && out == Ok(Some(t))) ||
                     (later.ensures((&latest,&t),false) && out == Ok(Some(latest)))) &&
                    if directory {
                        after == before.push(after.last()) && open.ensures((),Ok::<D,E>(after.last()))
                    } else { after == before }
                }
            ))
        }
    }),
{
    let Some(time) = entry_time(same, git, modified)? else { return Ok(None); };
    let newest = if later(&latest, &time) { time } else { latest };
    match visit(same, git, directory, file, link) {
        Visit::Reject => return Ok(None),
        Visit::Descend => {
            let child = open()?;
            pending.push(child);
        }
        Visit::Leaf => (),
    }
    Ok(Some(newest))
}

/// Keep successful removals and diagnostic order even when a sibling fails.
pub fn record_removal<E, F, O>(
    removed: usize, failures: &mut Vec<String>, outcome: Result<bool,E>, describe: F, overflow: O,
) -> (out: Result<usize,E>)
    where F: FnOnce(E) -> String, O: FnOnce() -> E,
    requires forall|e:E| describe.requires((e,)), overflow.requires(()),
    ensures match outcome {
        Err(e) => out == Ok(removed) && final(failures)@ == old(failures)@.push(final(failures)@.last())
            && describe.ensures((e,),final(failures)@.last()),
        Ok(done) => final(failures)@ == old(failures)@ &&
            if done && removed == usize::MAX {
                out.is_err() && overflow.ensures((),out->Err_0)
            } else {
                out.is_ok() && out->Ok_0 as int == removed as int + if done {1int} else {0int}
            },
    },
{
    match outcome {
        Err(error) => {
            failures.push(describe(error));
            Ok(removed)
        }
        Ok(done) => match next_removed(removed, done) {
            Some(count) => Ok(count),
            None => Err(overflow()),
        }
    }
}

/// Keep the lease alive until the owner marker and the empty directory are removed.
pub fn dispose_owned<L,E,C,M,D>(lease:Result<Option<L>,E>,contents:C,marker:M,directory:D)
    -> (out:Result<bool,E>)
    where C:FnOnce()->Result<(),E>,M:FnOnce()->Result<(),E>,D:FnOnce()->Result<(),E>,
    requires contents.requires(()),marker.requires(()),directory.requires(()),
    ensures match lease {
        Err(e)=>out==Err(e),
        Ok(None)=>out==Ok(false),
        Ok(Some(_))=> (out.is_err() && contents.ensures((),Err::<(),E>(out->Err_0)))
            || (contents.ensures((),Ok::<(),E>(())) && (
                (out.is_err() && marker.ensures((),Err::<(),E>(out->Err_0))) ||
                (marker.ensures((),Ok::<(),E>(())) && match out {
                    Err(e)=>directory.ensures((),Err::<(),E>(e)),
                    Ok(removed)=>removed && directory.ensures((),Ok::<(),E>(())),
                }))),
    },
{
    let Some(_exclusive)=lease? else { return Ok(false); };
    contents()?;
    marker()?;
    directory()?;
    Ok(true)
}

pub fn prepare_owned<M,T,P,E,B,G,S>(lock:Result<M,E>,business:B,git:G,sweep:S) -> (out:Result<T,E>)
    where B:FnOnce()->Result<T,E>,G:FnOnce()->Result<P,E>,S:FnOnce(&T,&P,u64)->Result<usize,E>,
    requires business.requires(()),git.requires(()),forall|t:&T,p:&P| sweep.requires((t,p,86400u64)),
    ensures match lock {
        Err(e)=>out==Err(e),
        Ok(_)=> (out.is_err() && business.ensures((),Err::<T,E>(out->Err_0))) ||
            exists|held:T| #[trigger] business.ensures((),Ok::<T,E>(held)) &&
                ((out.is_err() && git.ensures((),Err::<P,E>(out->Err_0))) ||
                exists|protected:P,r:Result<usize,E>| git.ensures((),Ok::<P,E>(protected)) &&
                    #[trigger] sweep.ensures((&held,&protected,86400u64),r) &&
                    out==match r {Ok(_)=>Ok(held),Err(e)=>Err(e)}),
    },
{
    let _machine=lock?;
    let held=business()?;
    let protected=git()?;
    sweep(&held,&protected,86400)?;
    Ok(held)
}

pub fn maintain_checked<T,E,D,S>(seconds: u64, invalid: E, directory: D, sweep: S)
    -> (out: Result<usize,E>)
    where D: FnOnce() -> Result<Option<T>,E>, S: FnOnce(T,u64) -> Result<usize,E>,
    requires directory.requires(()), forall|t:T| sweep.requires((t,seconds)),
    ensures if seconds == 0 { out == Err(invalid) }
        else { (out.is_err() && directory.ensures((),Err::<Option<T>,E>(out->Err_0)))
            || (out == Ok(0usize) && directory.ensures((),Ok::<Option<T>,E>(None)))
            || exists|t:T| #[trigger] directory.ensures((),Ok::<Option<T>,E>(Some(t)))
                && sweep.ensures((t,seconds),out) },
{
    if seconds == 0 { return Err(invalid); }
    match directory()? {
        None => Ok(0),
        Some(held) => sweep(held,seconds),
    }
}

pub fn reported_exit<E,F: FnOnce(E)>(exit: u8, refresh: Result<(),E>, report: F) -> (code: u8)
    requires forall|e:E| report.requires((e,)),
    ensures code == exit, refresh.is_err() ==> report.ensures((refresh->Err_0,),()),
{
    if let Err(error) = refresh { report(error); }
    exit
}

/// A marker can only be created in the empty, privately allocated child.
pub fn allow_claim<T,E,F: FnOnce() -> Result<Option<T>,E>>(parent: bool, name: bool, empty: F,
    invalid: E, occupied: E) -> (out: Result<T,E>)
    requires empty.requires(()),
    ensures if !parent || !name { out == Err(invalid) }
        else { (out.is_err() && empty.ensures((),Err::<Option<T>,E>(out->Err_0)))
            || (empty.ensures((),Ok::<Option<T>,E>(None)) && out == Err(occupied))
            || (out.is_ok() && empty.ensures((),Ok::<Option<T>,E>(Some(out->Ok_0)))) },
{
    if !parent || !name { return Err(invalid); }
    match empty()? { Some(lease) => Ok(lease), None => Err(occupied) }
}

pub open spec fn suffix_char(c: u8) -> bool {
    48 <= c <= 57 || 65 <= c <= 90 || 97 <= c <= 122
}

pub fn allocation_suffix(s: &[u8]) -> (valid: bool)
    ensures valid == (s.len() == 16 && forall|i:int| 0 <= i < s.len() ==> suffix_char(s@[i])),
{
    if s.len() != 16 { return false; }
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), s.len() == 16,
            forall|j:int| 0 <= j < i ==> suffix_char(s@[j]),
        decreases s.len() - i,
    {
        let c = s[i];
        if !((48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122)) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn allocation_name(name: Option<&[u8]>, prefix: &[u8]) -> (valid: bool)
    ensures valid == (name.is_some() && name->Some_0.len() == prefix.len() + 16
        && name->Some_0@.take(prefix.len() as int) == prefix@
        && forall|i:int| prefix.len() <= i < name->Some_0.len() ==> suffix_char(name->Some_0@[i])),
{
    let Some(s) = name else { return false; };
    let n = prefix.len();
    if s.len() < n || s.len() - n != 16 { return false; }
    let mut k = 0;
    while k < n
        invariant k <= n == prefix.len(), s.len() == n + 16, name == Some(s),
            forall|j:int| 0 <= j < k ==> s@[j] == prefix@[j],
        decreases n-k,
    {
        if s[k] != prefix[k] {
            assert(s@.take(n as int)[k as int] != prefix@[k as int]);
            assert(s@.take(n as int) != prefix@);
            return false;
        }
        k += 1;
    }
    assert(s@.take(n as int) =~= prefix@);
    let tail = vstd::slice::slice_subrange(s,n,s.len());
    let accepted = allocation_suffix(tail);
    proof { if accepted {
        assert forall|i:int| n <= i < s.len() implies suffix_char(s@[i]) by {
            assert(tail@[i-n] == s@[i]);
        }
    } else {
        let i = choose|i:int| 0 <= i < tail.len() && !suffix_char(tail@[i]);
        assert(tail@[i] == s@[i+n]);
    } }
    accepted
}

pub fn marker_check<E,R,M>(metadata: Result<Option<(bool,u64)>,E>, read: R, missing: M)
    -> (out: Result<bool,E>)
    where R: FnOnce() -> Result<bool,E>, M: FnOnce() -> Result<bool,E>,
    requires read.requires(()), missing.requires(()),
    ensures match metadata {
        Err(error) => out == Err(error),
        Ok(None) => missing.ensures((),out),
        Ok(Some((file,size))) => if file && size <= 64 { read.ensures((),out) }
            else { out == Ok(false) },
    },
{
    match metadata? {
        None => missing(),
        Some((file,size)) => if file && size <= 64 { read() } else { Ok(false) },
    }
}

/// Only the current successful owner may recover an interrupted marker write.
pub fn signature<E,F: FnOnce() -> Result<bool,E>>(immediate: bool, complete: bool, prefix: bool, alone: F)
    -> (out: Result<bool,E>)
    requires alone.requires(()),
    ensures if complete { out == Ok(true) }
        else if immediate && prefix { alone.ensures((),out) }
        else { out == Ok(false) },
{
    let partial = immediate && !complete && prefix && alone()?;
    Ok(native_policy::marker_owned(complete,partial,false))
}

pub fn missing_marker<E,F: FnOnce() -> Result<bool,E>>(immediate: bool, empty: F)
    -> (out: Result<bool,E>)
    requires empty.requires(()),
    ensures if immediate { empty.ensures((),out) } else { out == Ok(false) },
{
    Ok(native_policy::marker_owned(false,false,immediate && empty()?))
}

/// Missing idle observations fail closed. Check the path again under the held lease.
pub fn confirm_disposal<E,I,P>(keep: Option<u64>, owns: bool, idle: I, same_path: P)
    -> (out: Result<bool,E>)
    where I: FnOnce() -> Result<Option<u64>,E>, P: FnOnce() -> Result<bool,E>,
    requires idle.requires(()), same_path.requires(()),
    ensures match keep {
        None => (out.is_err() && same_path.ensures((),Err::<bool,E>(out->Err_0)))
            || exists|same:bool| #[trigger] same_path.ensures((),Ok::<bool,E>(same))
                && out == Ok(owns && same),
        Some(seconds) => if !owns { out == Ok(false) }
            else { (out.is_err() && idle.ensures((),Err::<Option<u64>,E>(out->Err_0)))
                || exists|age:Option<u64>| #[trigger] idle.ensures((),Ok::<Option<u64>,E>(age))
                    && if age.is_some() && age.unwrap() >= seconds && age.unwrap() >= 21600 {
                        same_path.ensures((),out)
                    } else { out == Ok(false) }
            },
    },
{
    if let Some(seconds) = keep {
        if !owns || !native_policy::temporary_idle(idle()?,seconds) { return Ok(false); }
    }
    Ok(native_policy::removable(true,owns,same_path()?))
}

pub fn exclusive<T,E,F>(generated: bool, protected: bool, directory: F, lock: impl FnOnce() -> Result<Option<T>,E>)
    -> (out: Result<Option<T>,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires directory.requires(()), lock.requires(()),
    ensures if !generated || protected { out == Ok(None) }
        else { (out.is_err() && directory.ensures((),Err::<bool,E>(out->Err_0)))
            || (out == Ok(None) && directory.ensures((),Ok::<bool,E>(false)))
            || (directory.ensures((),Ok::<bool,E>(true)) && lock.ensures((),out)) },
{
    if !native_policy::candidate(generated,protected) || !directory()? { return Ok(None); }
    lock()
}

/// Return the original exclusive lease only after the final path observation.
pub fn admitted_lease<L, E, M, I, P>(
    lease: L, keep: Option<u64>, elapsed: Option<u64>, marker: M, idle: I, same: P,
) -> (out: Result<Option<L>,E>)
    where M: FnOnce() -> Result<bool,E>, I: FnOnce() -> Result<Option<u64>,E>,
        P: FnOnce() -> Result<bool,E>,
    requires marker.requires(()), idle.requires(()), same.requires(()),
    ensures ({
        let ready = keep.is_none() || (keep->Some_0 > 0 && elapsed.is_some() && elapsed->Some_0 >= keep->Some_0);
        if !ready { out == Ok(None) }
        else {
            (out.is_err() && marker.ensures((),Err::<bool,E>(out->Err_0))) ||
            (exists|owns:bool| #[trigger] marker.ensures((),Ok::<bool,E>(owns)) && (
                if keep.is_none() {
                    (out.is_err() && same.ensures((),Err::<bool,E>(out->Err_0))) ||
                    (exists|matches:bool| #[trigger] same.ensures((),Ok::<bool,E>(matches))
                        && out == Ok(if owns && matches { Some(lease) } else { None }))
                } else if !owns { out == Ok(None) }
                else {
                    (out.is_err() && idle.ensures((),Err::<Option<u64>,E>(out->Err_0))) ||
                    (exists|age:Option<u64>| #[trigger] idle.ensures((),Ok::<Option<u64>,E>(age)) &&
                        if age.is_some() && age->Some_0 >= keep->Some_0 && age->Some_0 >= 21600 {
                            match out {
                                Err(e) => same.ensures((),Err::<bool,E>(e)),
                                Ok(None) => same.ensures((),Ok::<bool,E>(false)),
                                Ok(Some(l)) => l == lease && same.ensures((),Ok::<bool,E>(true)),
                            }
                        } else { out == Ok(None) })
                }
            ))
        }
    }),
{
    if !native_policy::time_ready(keep, elapsed) { return Ok(None); }
    let owns = marker()?;
    if confirm_disposal(keep, owns, idle, same)? { Ok(Some(lease)) } else { Ok(None) }
}

/// A replaced allocation must never be removed using an earlier lease.
pub fn release_checked<E,F: FnOnce() -> u8>(same: Result<Option<bool>,E>, changed: E, remove: F)
    -> (out: Result<u8,E>)
    requires remove.requires(()),
    ensures match same {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(0u8),
        Ok(Some(false)) => out == Err(changed),
        Ok(Some(true)) => out.is_ok() && remove.ensures((),out->Ok_0),
    },
{
    match same? {
        None => Ok(0),
        Some(false) => Err(changed),
        Some(true) => Ok(remove()),
    }
}

pub fn after_child<T,E,R,C>(code: Option<i32>, signal: Option<i32>, lease: T, retain: R, clean: C)
    -> (out: Result<u8,E>)
    where R: FnOnce(T,u8), C: FnOnce(T) -> Result<(),E>,
    requires forall|n:u8| retain.requires((lease,n)), clean.requires((lease,)),
    ensures if code == Some(0i32) {
        match out {
            Err(e) => clean.ensures((lease,),Err::<(),E>(e)),
            Ok(status) => status == 0 && clean.ensures((lease,),Ok::<(),E>(())),
        }
    } else {
        out.is_ok() && out->Ok_0 != 0 && retain.ensures((lease,out->Ok_0),())
            && out->Ok_0 as int == match code {
                Some(value) => if 1 <= value <= 255 { value as int } else { 1int },
                None => match signal {
                    Some(value) => if 1 <= value <= 127 { 128 + value as int } else { 1int },
                    None => 1int,
                },
            }
    },
{
    match native_outcome(code,signal) {
        NativeOutcome::Retain(exit) => { retain(lease,exit); Ok(exit) }
        NativeOutcome::CleanUp => { clean(lease)?; Ok(0) }
    }
}

enum NativeOutcome { CleanUp, Retain(u8) }

/// Successful children release the scratch directory. Failed children keep their status.
fn native_outcome(code: Option<i32>, signal: Option<i32>) -> (outcome: NativeOutcome)
    ensures match outcome {
        NativeOutcome::CleanUp => code == Some(0i32),
        NativeOutcome::Retain(exit) => code != Some(0i32) && exit > 0 && exit as int == match code {
            Some(value) => if 1 <= value <= 255 { value as int } else { 1int },
            None => match signal {
                Some(value) => if 1 <= value <= 127 { 128 + value as int } else { 1int },
                None => 1int,
            },
        },
    },
{
    match native_policy::shell_exit(code, signal) {
        0 => NativeOutcome::CleanUp,
        exit => NativeOutcome::Retain(exit),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use std::collections::HashSet;
#[cfg(not(verus_keep_ghost))]
use std::ffi::{OsStr, OsString};
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File, OpenOptions};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, ErrorKind};
#[cfg(not(verus_keep_ghost))]
use std::os::unix::ffi::OsStrExt;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
#[cfg(not(verus_keep_ghost))]
use std::os::unix::process::{CommandExt, ExitStatusExt};
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use std::process::Command;
#[cfg(not(verus_keep_ghost))]
use std::time::{Duration, SystemTime};

#[cfg(not(verus_keep_ghost))]
const BUSINESS: &str = "target/native-checks";
#[cfg(not(verus_keep_ghost))]
const PREFIX: &str = "check-";
#[cfg(not(verus_keep_ghost))]
const OWNER: &str = ".chrono-native-owner";

/// Use the caller's open file description for a serialized nested maintenance step.
/// The carrier contains raw descriptor numbers, never a trusted "locked" flag.
#[cfg(not(verus_keep_ghost))]
// verus-boundary b7267d3e080a581141754e82920be65250fac74141c4545eb0b47336f1e2f5c0 Read OS descriptors, duplicate them with fcntl and supply handles, metadata and lock effects to duplicate_result, choose_lock and inherited_lock.
fn maintenance_lock() -> io::Result<File> {
    use std::os::fd::FromRawFd;
    let root = File::open("/")?;
    let expected = identity(&root.metadata()?);
    let carrier = std::env::var_os("CHRONO_PROCESS_FDS");
    let descriptors = carrier
        .as_deref()
        .map(|text| {
            text.to_str()
                .ok_or_else(|| io::Error::other("invalid process descriptors"))
        })
        .transpose()?
        .into_iter()
        .flat_map(|text| text.split(','))
        .collect::<Vec<_>>();
    choose_lock(
        descriptors.len(),
        |index| {
            let fd = descriptor(descriptors[index].parse().ok())
                .ok_or_else(|| io::Error::other("invalid process descriptor"))?;
            // SAFETY: fcntl validates the raw descriptor and returns a new owned descriptor.
            let duplicate = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) };
            let duplicate = duplicate_result(duplicate, io::Error::last_os_error)?;
            // SAFETY: only this File owns the successful duplicate.
            let inherited = unsafe { File::from_raw_fd(duplicate) };
            let same = identity(&inherited.metadata()?) == expected;
            inherited_lock(inherited, same, |file| {
                file.try_lock().map_err(io::Error::from)
            })
        },
        || {
            root.lock()?;
            Ok(root)
        },
    )
    .0
}

/// Caller holds the producer's exclusive lease. Keep one iterator per level,
/// never follow links or take custody of a nested checkout or another volume.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3058339e813786b1a3c4e6eb505c17bd960c5407fc1fc09ac400a3eb28332ed0 Enumerate OS directory entries and supply timestamps, devices, file kinds and iterator observations to directory_age, next_member and inspect_member.
fn idle_seconds(path: &Path) -> std::io::Result<Option<u64>> {
    use std::os::unix::fs::MetadataExt;
    let root = fs::symlink_metadata(path)?;
    directory_age(
        root.is_dir(),
        || root.modified(),
        |mut latest| {
            let mut pending = vec![fs::read_dir(path)?];
            while let Some(entries) = pending.last_mut() {
                let observed = entries.next();
                let Some(entry) = next_member(&mut pending, observed)? else {
                    continue;
                };
                let meta = entry.metadata()?;
                let same = meta.dev() == root.dev();
                let git = same
                    && entry
                        .file_name()
                        .eq_ignore_ascii_case(std::ffi::OsStr::new(".git"));
                let Some(newest) = inspect_member(
                    &mut pending,
                    latest,
                    same,
                    git,
                    meta.is_dir(),
                    meta.is_file(),
                    meta.is_symlink(),
                    || meta.modified(),
                    |old, next| next > old,
                    || fs::read_dir(entry.path()),
                )?
                else {
                    return Ok(None);
                };
                latest = newest;
            }
            Ok(Some(latest))
        },
        |latest| latest.elapsed().ok().map(|age| age.as_secs()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cc8410c28fcc76e1a46075afe92144106ccbfd05b2ae14936b1c0c8e80ec9fdc Open an OS directory with DIRECTORY and NOFOLLOW flags.
fn physical_directory(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .read(true)
        .custom_flags((rustix::fs::OFlags::DIRECTORY | rustix::fs::OFlags::NOFOLLOW).bits() as i32)
        .open(path)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ecc0170a9e375893ecbcd24fda904ad48b49c6a7a3071233492f81571dfe46f6 Enumerate OS path components for ensure_component and hold the directory gate.
fn directory(root: &Path, business: &str, create: bool) -> io::Result<(PathBuf, File)> {
    let mut path = root.to_owned();
    for component in Path::new(business).components() {
        path.push(component);
        ensure_component(
            create,
            || fs::create_dir(&path).map_err(|e| (e.kind() == ErrorKind::AlreadyExists, e)),
            || physical_directory(&path),
        )?;
    }
    let gate = physical_directory(&path)?;
    gate.lock()?;
    Ok((path, gate))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 352723a9a47ffae3d47d7dac805b60c9bf1bb3b931f79664bf37c6ed5c1f81cb Format the device and inode read from Unix metadata.
fn identity(metadata: &fs::Metadata) -> String {
    format!("{} {}\n", metadata.dev(), metadata.ino())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a97ac6ece42bd7406498c5a1d733a81c7ad344fc0a05432f93cf0bd009466ef1 Supply Git status and NUL-separated native path components to tracked_entry and check_tracked_name.
fn tracked(root: &Path, git: &OsStr, business: &str) -> io::Result<HashSet<OsString>> {
    let out = Command::new(git)
        .current_dir(root)
        .args([
            "ls-files",
            "--cached",
            "--with-tree=HEAD",
            "-z",
            "--",
            business,
        ])
        .output()?;
    let stdout = tracked_entry(out.status.success().then_some(out.stdout), || {
        io::Error::other(format!(
            "git ls-files {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ))
    })?;
    let mut protected = HashSet::new();
    for entry in stdout.split(|c| *c == 0) {
        let path = Path::new(OsStr::from_bytes(entry));
        let name = path
            .strip_prefix(business)
            .ok()
            .and_then(|p| p.components().next());
        let name = check_tracked_name(entry.is_empty(), name, || {
            io::Error::other("unexpected tracked path in native check directory")
        })?;
        protected.extend(name.map(|part| part.as_os_str().to_owned()));
    }
    Ok(protected)
}

/// Parse the former runner's positional integer and its argparse diagnostics.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 96ff75d8c1632bf5399839f53a56cc6afa421ba6579791c8a7ee6fc6848efef7 Decode OS arguments and Unicode, observe the platform limit and floating point parse and render diagnostics under verified help, argument, retention and exit decisions.
pub fn legacy_cli(root: &Path, argument: &OsStr, git: &OsStr) -> io::Result<u8> {
    use crate::verified_bindings::development::quoted_arg;
    const USAGE: &str = "usage: native-check.py [-h] seconds";
    let text = argument.to_str().unwrap_or("");

    let error = |message: &str| {
        eprintln!("{USAGE}\nnative-check.py: error: {message}");
        Ok(2)
    };
    let (option, inline) = text
        .split_once('=')
        .map_or((text, None), |(key, value)| (key, Some(value)));
    let wants_help = help_requested(option, text.strip_prefix('-').map(str::as_bytes));
    let negative_number = || {
        text.strip_prefix('-').is_some_and(|tail| {
            let decimal = |part: &str| part.chars().all(|c| legacy_decimal(c).is_some());
            negative_shape(
                !tail.is_empty(),
                decimal(tail),
                tail.split_once('.').map(|(whole, fraction)| {
                    (decimal(whole), !fraction.is_empty(), decimal(fraction))
                }),
            )
        })
    };
    match maintenance_argument(
        wants_help,
        inline,
        text.strip_prefix("-h"),
        text == "--",
        text.len() > 1 && text.starts_with('-') && !text.contains(' '),
        negative_number,
    ) {
        Argument::Unexpected(value) => {
            return error(&format!(
                "argument -h/--help: ignored explicit argument {}",
                quoted_arg(OsStr::new(value))
            ));
        }
        Argument::Missing => return error("the following arguments are required: seconds"),
        Argument::Seconds => (),
        Argument::Help => {
            let heading = if cfg!(target_os = "macos") {
                "optional arguments"
            } else {
                "options"
            };
            println!(
                "{USAGE}\n\nCollect native-check Cargo originals and maintain previously allocated check\ndirectories.\n\npositional arguments:\n  seconds\n\n{heading}:\n  -h, --help  show this help message and exit"
            );
            return Ok(0);
        }
    }
    let digits = text.trim();
    let magnitude = digits.strip_prefix(['+', '-']).unwrap_or(digits);
    let normalized: Vec<u8> = magnitude
        .chars()
        .map(|c| {
            if c == '_' {
                b'_'
            } else {
                legacy_decimal(c).map_or(0, |digit| b'0' + digit)
            }
        })
        .collect();
    // Ubuntu's deployed Python limits decimal conversions, while the system
    // interpreter on the configured macOS runner has no default digit limit.
    let digit_limit = digit_bound(
        std::env::var("PYTHONINTMAXSTRDIGITS")
            .ok()
            .and_then(|limit| limit.parse::<usize>().ok()),
        cfg!(target_os = "linux"),
    );
    let digits_in_input = normalized.iter().filter(|ch| ch.is_ascii_digit()).count();
    let seconds = match retention(
        limited_magnitude(digits_in_input, digit_limit, || {
            native_policy::retention_magnitude(&normalized)
        }),
        digits.starts_with('-'),
        digits_in_input,
        || {
            let decimal: String = normalized
                .iter()
                .filter(|ch| ch.is_ascii_digit())
                .map(|&ch| char::from(ch))
                .collect();
            decimal.parse::<f64>().is_ok_and(|n| n.is_finite())
        },
    ) {
        Retention::Invalid => {
            return error(&format!(
                "argument seconds: invalid int value: {}",
                quoted_arg(argument)
            ));
        }
        Retention::NonPositive => return error("retention must be positive"),
        Retention::Sweep(seconds) => seconds,
    };
    legacy_exit(
        sweep_legacy(root, seconds, git, &mut io::stdout().lock()),
        || {
            let file = root.join(".chrono-harness/native-check.py");
            let file = file.display();
            eprintln!(
                "Traceback (most recent call last):\n  File \"{file}\", line 82, in <module>\n    maintain(args.seconds)\n  File \"{file}\", line 69, in maintain\n    cutoff = time.time() - seconds"
            );
            if cfg!(target_os = "linux") {
                eprintln!("             ~~~~~~~~~~~~^~~~~~~~~");
            }
            eprintln!("OverflowError: int too large to convert to float");
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa5fd5f610a850c5b8cb4a4210034784cba5aadb001d0f496ab4c97f88272e26 Supply the Unicode category callback for non-ASCII code points to decimal_value and decimal_digit.
fn legacy_decimal(c: char) -> Option<u8> {
    use unicode_general_category::{GeneralCategory::DecimalNumber, get_general_category};
    // Adjacent Unicode Nd styles occupy groups of ten.
    decimal_value(c as u32, || {
        decimal_digit(c as u32, |code| {
            char::from_u32(code).is_some_and(|c| get_general_category(c) == DecimalNumber)
        })
        .0
    })
}

/// Sweep only the layout used by runner's former allocator, under its directory locks.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 81836006c47b21f652c2c74599b2e27259f2dca22ac429599358d61c6c363aa2 Pass the native root, Git executable, stream and finite seconds to sweep_legacy and discard its overflow flag.
pub fn maintain_legacy(
    root: &Path,
    seconds: u64,
    git: &OsStr,
    output: &mut impl io::Write,
) -> io::Result<()> {
    sweep_legacy(root, Some(seconds), git, output).map(|_| ())
}

/// None denotes a positive Python integer too large to compute a float cutoff.
/// The legacy entry reaches that conversion only after acquiring the gate and Git inputs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8eb0da55d8bf607695854b127077f33cd0305be582b3187b2e77fbfa52e53686 Provide OS locks, Git names, directory iteration, disposal and output effects to allow_maintenance, sweep_window and legacy_removal.
fn sweep_legacy(
    root: &Path,
    seconds: Option<u64>,
    git: &OsStr,
    output: &mut impl io::Write,
) -> io::Result<bool> {
    let held = allow_maintenance(
        seconds,
        io::Error::other("retention must be positive"),
        maintenance_lock,
        || {
            optional_path(
                directory(root, BUSINESS, false).map_err(|e| (e.kind() == ErrorKind::NotFound, e)),
            )
        },
        || tracked(root, git, BUSINESS),
    )?;
    sweep_window(
        held,
        seconds,
        |(_machine, (business, _gate), protected), seconds| {
            let mut failures = Vec::new();
            for entry in fs::read_dir(business)? {
                let entry = entry?;
                let name = entry.file_name();
                let generated =
                    crate::verified_bindings::artifact_identity::legacy_run_name(name.as_bytes());
                let eligible = sweep_result(generated, protected.contains(&name), || {
                    entry.file_type().map(|file| file.is_dir())
                });
                legacy_removal(
                    eligible,
                    &mut failures,
                    || {
                        dispose(
                            &entry.path(),
                            &protected,
                            Some(Duration::from_secs(seconds)),
                        )
                    },
                    |e| format!("{}: {e}", entry.path().display()),
                    || {
                        let path = entry.path();
                        output.write_all(b"removed ")?;
                        output.write_all(path.as_os_str().as_bytes())?;
                        output.write_all(b"\n")?;
                        output.flush()
                    },
                )?;
            }
            sweep_count(true, failures.len(), || {
                io::Error::other(failures.join("; "))
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary af76302ae0dde862cc567ce3bffa5f62d12aa22b121fe2cc0085a857e7022ffc Supply raw OS filename bytes and the tempfile prefix to allocation_name.
fn generated_name(path: &Path) -> bool {
    allocation_name(path.file_name().map(OsStr::as_bytes), PREFIX.as_bytes())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ebc40599aad1979ac80ad9f6f4c1e24a697b1ba5497d049ed0c241b78dd1b9f5 Provide OS lock outcomes and marker, time and inode observations to try_exclusive, optional_path and admitted_lease.
fn disposable(
    path: &Path,
    protected: &HashSet<OsString>,
    age: Option<Duration>,
) -> io::Result<Option<File>> {
    let name = path.file_name().and_then(OsStr::to_str).unwrap_or_default();
    let generated = generated_name(path)
        || crate::verified_bindings::artifact_identity::legacy_run_name(name.as_bytes());
    let Some(lease) = exclusive(
        generated,
        protected.contains(OsStr::new(name)),
        || path.symlink_metadata().map(|meta| meta.is_dir()),
        || {
            let lease = physical_directory(path)?;
            let status = lease.try_lock().map_err(|e| match e {
                std::fs::TryLockError::WouldBlock => None,
                std::fs::TryLockError::Error(error) => Some(error),
            });
            try_exclusive(lease, status)
        },
    )?
    else {
        return Ok(None);
    };
    let stat = lease.metadata()?;
    let keep = age.map(|d| d.as_secs());
    let elapsed = keep
        .and_then(|_| stat.modified().ok())
        .and_then(|t| SystemTime::now().duration_since(t).ok())
        .map(|d| d.as_secs());
    admitted_lease(
        lease,
        keep,
        elapsed,
        || {
            let marker = path.join(OWNER);
            let observed = optional_path(
                marker
                    .symlink_metadata()
                    .map(|meta| (meta.is_file(), meta.len()))
                    .map_err(|e| (e.kind() == ErrorKind::NotFound, e)),
            );
            marker_check(
                observed,
                || {
                    let content = fs::read(&marker)?;
                    let expected = identity(&stat);
                    signature(
                        age.is_none(),
                        content == expected.as_bytes(),
                        expected.as_bytes().starts_with(&content),
                        || {
                            Ok::<_, io::Error>(
                                fs::read_dir(path)?
                                    .take(2)
                                    .collect::<io::Result<Vec<_>>>()?
                                    .len()
                                    == 1,
                            )
                        },
                    )
                },
                || {
                    missing_marker(age.is_none(), || {
                        Ok::<_, io::Error>(fs::read_dir(path)?.next().is_none())
                    })
                },
            )
        },
        || idle_seconds(path),
        || Ok(identity(&path.symlink_metadata()?) == identity(&stat)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fb14c1aa65335e54d21b8b4a1beb8bf70580cf5f8a5ffd057b3c378aee03c3ae Supply directory iteration, file type and native removal calls to dispose_owned, remove_member and remove_marker.
fn dispose(path: &Path, protected: &HashSet<OsString>, age: Option<Duration>) -> io::Result<bool> {
    dispose_owned(
        disposable(path, protected, age),
        || {
            fs::read_dir(path)?.try_for_each(|entry| {
                let entry = entry?;
                remove_member(
                    entry.file_name().to_str(),
                    OWNER,
                    || entry.file_type().map(|kind| kind.is_dir()),
                    || fs::remove_dir_all(entry.path()),
                    || fs::remove_file(entry.path()),
                )
            })
        },
        || {
            let marker = path.join(OWNER);
            remove_marker(marker.exists(), || fs::remove_file(&marker))
        },
        || fs::remove_dir(path),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct ComponentScratch {
    root: PathBuf,
    business: &'static str,
    gate: File,
    lease: File,
}

#[cfg(not(verus_keep_ghost))]
impl ComponentScratch {
    // verus-boundary 732a7c219c5b42d87d5e9e2c84d974c83f6b28a22e795883c586180f33d1a366 Supply root-relative OS ancestors and physical opens to component_root, check_prefixes and optional_path.
    pub(crate) fn location(root: &Path, relative: &Path) -> io::Result<&'static str> {
        let business = component_root(|name| relative.as_os_str() == OsStr::new(name))
            .ok_or_else(|| io::Error::other("unexpected native directory root"))?;
        let prefixes: Vec<_> = relative
            .ancestors()
            .filter(|p| !p.as_os_str().is_empty())
            .collect();
        check_prefixes(prefixes.len(), |i| {
            let path = root.join(prefixes[prefixes.len() - 1 - i]);
            optional_path(
                physical_directory(&path).map_err(|e| (e.kind() == ErrorKind::NotFound, e)),
            )
            .map(|p| p.is_some())
        })
        .0?;
        Ok(business)
    }

    // verus-boundary 7c85d0ba046fb2b002b32ed846b120abe77db40ce5bf8a650a931bf5a75953ab Bind the maintenance lock, business directory, Git inputs and marked sweep to prepare_owned.
    pub(crate) fn prepare(root: &Path, business: &str) -> io::Result<File> {
        let (_, gate) = prepare_owned(
            maintenance_lock(),
            || directory(root, business, false),
            || tracked(root, OsStr::new("git"), business),
            |(path, _), protected, seconds| sweep_marked(path, protected, seconds),
        )?;
        Ok(gate)
    }

    // verus-boundary 0f17c9f4bc35b9ac6ae2c8f1c76b9da1aea299c26a24cbad54d64cce091517ad Open and share-lock the directory, then supply marker creation, gate unlock and descriptor inheritance to allow_claim and publish_claim.
    pub(crate) fn claim(
        root: PathBuf,
        business: &'static str,
        gate: File,
        path: &Path,
    ) -> io::Result<Self> {
        let lease = allow_claim(
            path.parent() == Some(root.join(business).as_path()),
            generated_name(path),
            || {
                let lease = physical_directory(path)?;
                lease.lock_shared()?;
                Ok(fs::read_dir(path)?.next().is_none().then_some(lease))
            },
            io::Error::other("unexpected native scratch path"),
            io::Error::other("native scratch directory is not empty"),
        );
        use std::io::Write;
        let lease = publish_claim(
            lease,
            |lease| {
                File::create_new(path.join(OWNER))?
                    .write_all(identity(&lease.metadata()?).as_bytes())
            },
            || gate.unlock(),
            |lease| {
                Ok(rustix::io::fcntl_setfd(
                    lease,
                    rustix::io::FdFlags::empty(),
                )?)
            },
        )?;
        Ok(Self {
            root,
            business,
            gate,
            lease,
        })
    }

    // verus-boundary 898a4d3f9de8b92657c8843cf571a52be15c6eb7e2727f64931758fda9ae100f Refresh lease mtime and supply locked stderr to record_failure.
    pub(crate) fn retain(self, path: &Path, status: u8) -> u8 {
        record_failure(
            status,
            path,
            self.lease.set_modified(SystemTime::now()),
            &mut io::stderr().lock(),
        )
    }

    // verus-boundary 04a7b0593c05055aa35687f07911b20bfec3ea20dd78051fe7cf1ce46a4b9547 Bind gate, Git, lease metadata and removal to remove_current and release_checked.
    pub(crate) fn release(self, path: &Path, remove: impl FnOnce() -> u8) -> io::Result<u8> {
        self.gate.lock()?;
        let held = identity(&self.lease.metadata()?);
        drop(self.lease);
        let protected = tracked(&self.root, OsStr::new("git"), self.business)?;
        remove_current(
            disposable(path, &protected, None),
            |file| file.metadata().map(|m| identity(&m) == held),
            io::Error::other("native scratch was replaced"),
            remove,
        )
    }
}

/// Report a failure to refresh the retained directory without losing the child outcome.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 633254e16fee32fec096f1a6f8cb969cb61d6e0641ab4a61299512bc6d62ec7a Supply the filesystem timestamp result and stderr writer to reported_exit.
pub fn record_failure(
    exit: u8,
    scratch: &Path,
    modified: io::Result<()>,
    diagnostics: &mut impl io::Write,
) -> u8 {
    reported_exit(exit, modified, |error| {
        let _ = writeln!(
            diagnostics,
            "could not refresh native scratch {}: {error}",
            scratch.display()
        );
    })
}

/// Run the host's native program with its private scratch path in CHRONO_NATIVE_SCRATCH.
/// The child inherits the shared lock even if its bootstrap parent is interrupted.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 17ce70c8ca58d919e2c1f1614ca589ad69a40de497199f894a792055ee867d9d Pass inherited child descriptor and command status to after_child and Git observations to cleanup_existing.
pub fn run(root: &Path, program: &OsStr, args: &[OsString], git: &OsStr) -> io::Result<u8> {
    let (business, gate) = directory(root, BUSINESS, true)?;
    let scratch = tempfile::Builder::new()
        .prefix(PREFIX)
        .rand_bytes(16)
        .tempdir_in(&business)?
        .keep();
    let lease = physical_directory(&scratch)?;
    lease.lock_shared()?;
    fs::write(scratch.join(OWNER), identity(&lease.metadata()?))?;
    gate.unlock()?;
    eprintln!("native check directory: {}", scratch.display());
    let child_lease = lease.try_clone()?;
    let mut cmd = Command::new(program);
    cmd.current_dir(root)
        .args(args)
        .env("CHRONO_NATIVE_SCRATCH", &scratch);
    // Only clear CLOEXEC in the forked child; sibling commands cannot inherit the descriptor.
    unsafe {
        cmd.pre_exec(move || {
            rustix::io::fcntl_setfd(&child_lease, rustix::io::FdFlags::empty())
                .map_err(io::Error::from)
        });
    }
    let status = cmd.status()?;
    drop(cmd);
    after_child(
        status.code(),
        status.signal(),
        lease,
        |lease, exit| {
            record_failure(
                exit,
                &scratch,
                lease.set_modified(SystemTime::now()),
                &mut io::stderr().lock(),
            );
        },
        |lease| {
            drop(lease);
            gate.lock()?;
            cleanup_existing(
                scratch.exists(),
                || tracked(root, git, BUSINESS),
                |protected| dispose(&scratch, &protected, None),
            )
        },
    )
}

/// Sweep this host's dedicated native build area from the host's periodic maintenance.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a0b9ea5613ffd3e893d8d16588e5ebed0261d107fe80da8a24e7b421eadd8a02 Supply machine and business locks, directory lookup and Git membership to optional_path and maintain_checked.
pub fn maintain(root: &Path, seconds: u64, git: &OsStr) -> io::Result<usize> {
    maintain_checked(
        seconds,
        io::Error::other("retention must be positive"),
        || {
            let machine = maintenance_lock()?;
            optional_path(
                directory(root, BUSINESS, false)
                    .map(|(business, gate)| (machine, business, gate))
                    .map_err(|e| (e.kind() == ErrorKind::NotFound, e)),
            )
        },
        |(_machine, business, _gate), seconds| {
            let tracked = tracked(root, git, BUSINESS)?;
            sweep_marked(&business, &tracked, seconds)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b4cb0ff6205034a71adad3d442df46047a1097bb4c144ffece67e39f45a01a7 Enumerate the filesystem, supplying Git membership and disposal outcomes to sweep_result, record_removal and sweep_count.
fn sweep_marked(business: &Path, tracked: &HashSet<OsString>, seconds: u64) -> io::Result<usize> {
    let mut removed = 0;
    let mut failures = Vec::new();
    for entry in fs::read_dir(business)? {
        let path = entry?.path();
        let protected = path.file_name().is_some_and(|name| tracked.contains(name));
        let outcome = sweep_result(generated_name(&path), protected, || {
            dispose(&path, tracked, Some(Duration::from_secs(seconds)))
        });
        removed = record_removal(
            removed,
            &mut failures,
            outcome,
            |e| format!("{}: {e}", path.display()),
            || io::Error::other("native scratch removal count overflow"),
        )?;
    }
    sweep_count(removed, failures.len(), || {
        io::Error::other(format!(
            "removed {removed}, preserved: {}",
            failures.join("; ")
        ))
    })
}
