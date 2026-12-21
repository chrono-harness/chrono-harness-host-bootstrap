//! owner 原始构建／发布资格的候选读取器；发布和租约仍由现有生命周期所有者执行。
#[cfg(verus_keep_ghost)]
use super::artifact_identity as stage_identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_bindings::artifact_identity as stage_identifiers;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn reuse_or_build<A,T,N:FnOnce()->T,R:FnOnce(A)->Result<T,String>>(
    candidate:Result<Option<A>,String>,empty:N,reuse:R,
) -> (out:Result<T,String>)
    requires empty.requires(()),forall|a:A| reuse.requires((a,)),
    ensures match candidate {
        Err(e) => out == Err(e),
        Ok(None) => out.is_ok() && empty.ensures((),out->Ok_0),
        Ok(Some(a)) => reuse.ensures((a,),out),
    },
{
    match candidate? { None => Ok(empty()), Some(a) => reuse(a) }
}

pub fn require_same<'a,D:FnOnce(&'a str)->String>(first:Option<&'a str>,difference:D)
    -> (out:Result<(),String>)
    requires forall|key:&'a str| difference.requires((key,)),
    ensures match first {
        None => out == Ok(()),
        Some(key) => out.is_err() && difference.ensures((key,),out->Err_0),
    },
{
    match first { None => Ok(()), Some(key) => Err(difference(key)) }
}

pub fn reuse_row<T,F:FnOnce(&T)->bool,D:FnOnce(&T)->String>(row:Option<T>,same:F,changed:D)
    -> (out:Result<T,String>)
    requires forall|t:&T| same.requires((t,)),forall|t:&T| changed.requires((t,)),
    ensures match row {
        None => out.is_err() && out->Err_0@ == "owner construction is missing a declared operation"@,
        Some(r) => (out == Ok(r) && same.ensures((&r,),true)) ||
            (out.is_err() && same.ensures((&r,),false) && changed.ensures((&r,),out->Err_0)),
    },
{
    let Some(r)=row else {return Err("owner construction is missing a declared operation".to_string());};
    if same(&r) { Ok(r) } else { Err(changed(&r)) }
}

pub fn stage_inputs<'a,T,F:FnOnce(&'a str,&'a str)->Result<T,String>,L:FnOnce()->T>(
    origin:Option<(&'a str,&'a str)>,fixed:F,local:L,
) -> (out:Result<T,String>)
    requires forall|c:&'a str,t:&'a str| fixed.requires((c,t)),local.requires(()),
    ensures match origin {
        Some((commit,tree)) => fixed.ensures((commit,tree),out),
        None => out.is_ok() && local.ensures((),out->Ok_0),
    },
{
    match origin { Some((commit,tree)) => fixed(commit,tree), None => Ok(local()) }
}

pub fn stage_declaration<F:FnOnce()->bool>(declared:bool,path:F) -> (out:Result<(),&'static str>)
    requires path.requires(()),
    ensures if !declared { out == Err("owner stage declaration differs") }
        else { (out == Ok(()) && path.ensures((),true))
            || (out == Err("owner stage declaration differs") && path.ensures((),false)) },
{
    if !declared || !path() { Err("owner stage declaration differs") } else { Ok(()) }
}

pub fn installed_files<F:Fn(usize)->Result<bool,String>>(same_paths:bool,count:usize,check:F)
    -> (out:Result<(),String>)
    requires forall|i:usize| i<count ==> check.requires((i,)),
    ensures if !same_paths { out.is_err() && out->Err_0@ == "selected owner original installed set differs"@ }
        else { match out {
            Ok(()) => forall|i:usize| i<count ==> check.ensures((i,),Ok(true)),
            Err(e) => exists|i:usize,r:Result<bool,String>| i<count && #[trigger] check.ensures((i,),r)
                && (r == Err(e) || (r == Ok(false) && e@ == "selected owner original installed bytes differ"@))
                && forall|j:usize| j<i ==> check.ensures((j,),Ok(true)),
        }},
{
    if !same_paths { return Err("selected owner original installed set differs".to_string()); }
    let mut i=0;
    while i<count
        invariant same_paths, i<=count, forall|j:usize| j<count ==> check.requires((j,)),
            forall|j:usize| j<i ==> check.ensures((j,),Ok(true)),
        decreases count-i,
    {
        let result=check(i);
        assert(check.ensures((i,),result));
        match result {
            Err(e) => { assert(check.ensures((i,),Err(e))); return Err(e); },
            Ok(false) => {
                assert(check.ensures((i,),Ok(false)));
                return Err("selected owner original installed bytes differ".to_string());
            },
            Ok(true) => { assert(check.ensures((i,),Ok(true))); },
        }
        i+=1;
    }
    Ok(())
}

pub fn recovered_report(count:usize,directory:Option<&str>)->(out:Result<String,&'static str>)
    ensures if count==1 && directory.is_some() {
        out.is_ok() && out->Ok_0@==directory.unwrap()@+"/report.json"@
    } else {out==Err("installed stage stream directory missing or ambiguous")},
{
    if count==1 {
        if let Some(root)=directory {
            let mut path=root.to_string();
            path.push_str("/report.json");
            return Ok(path);
        }
    }
    Err("installed stage stream directory missing or ambiguous")
}

pub fn select_stage<'a,F>(
    source: Result<StageSource,String>, stage: &'a str, slot: &'a str, installed: &'a str, recover: F,
) -> (out: Result<(String,&'a str),String>)
    where F: FnOnce() -> Result<String,String>,
    requires recover.requires(()),
    ensures match source {
        Err(e) => out == Err(e),
        Ok(StageSource::Retained) => out.is_ok() && out->Ok_0.0@ == stage@ && out->Ok_0.1 == slot,
        Ok(StageSource::Slot) => out.is_ok() && out->Ok_0.0@ == stage@ && out->Ok_0.1 == stage,
        Ok(StageSource::Recover) => match out {
            Err(e) => recover.ensures((),Err::<String,String>(e)),
            Ok((path,reference)) => reference == installed && recover.ensures((),Ok::<String,String>(path)),
        },
    },
{
    match source? {
        StageSource::Retained => Ok((stage.to_string(),slot)),
        StageSource::Slot => Ok((stage.to_string(),stage)),
        StageSource::Recover => Ok((recover()?,installed)),
    }
}

#[derive(Debug,PartialEq,Eq)]
pub enum StageDirectory<'a> { Missing, Single(&'a str), Ambiguous }

/// More than one directory stays ambiguous, but later stream errors still have priority.
pub open spec fn pair_directory<'a>(before: StageDirectory<'a>, a: &'a str, b: &'a str)
    -> StageDirectory<'a>
{
    if a@ != b@ { StageDirectory::Ambiguous }
    else { match before {
        StageDirectory::Missing => StageDirectory::Single(a),
        StageDirectory::Single(path) if path@ == a@ => before,
        _ => StageDirectory::Ambiguous,
    } }
}

pub fn recovery_streams<'a, F>(
    before: StageDirectory<'a>, reuse: Option<(&str,&str)>, stage: &str, digest: &str,
    stdout: &'a str, stderr: &'a str, directory: F,
) -> (out: Result<StageDirectory<'a>,String>)
    where F: Fn(&'a str) -> Result<&'a str,String>,
    requires directory.requires((stdout,)), directory.requires((stderr,)),
    ensures if reuse.is_none() || reuse->Some_0.0@ != stage@ || reuse->Some_0.1@ != digest@ {
        out == Ok(before)
    } else {
        (out.is_err() && directory.ensures((stdout,),Err::<&str,String>(out->Err_0))) ||
        (exists|a:&'a str| #[trigger] directory.ensures((stdout,),Ok::<&str,String>(a)) && (
            (out.is_err() && directory.ensures((stderr,),Err::<&str,String>(out->Err_0))) ||
            (exists|b:&'a str| #[trigger] directory.ensures((stderr,),Ok::<&str,String>(b))
                && out == Ok(pair_directory(before,a,b)))
        ))
    },
{
    let Some((path,hash)) = reuse else { return Ok(before); };
    if !stage_reuse_matches(path,hash,stage,digest) { return Ok(before); }
    let a = directory(stdout)?;
    let b = directory(stderr)?;
    if !stage_identifiers::equal_text(a,b) { return Ok(StageDirectory::Ambiguous); }
    match before {
        StageDirectory::Missing => Ok(StageDirectory::Single(a)),
        StageDirectory::Single(old) if stage_identifiers::equal_text(old,a) => Ok(before),
        _ => Ok(StageDirectory::Ambiguous),
    }
}

pub fn recovery_path<'a,F>(parent: Option<&'a str>, state: bool, check: F)
    -> (out: Result<&'a str,String>)
    where F: FnOnce() -> Result<(),String>,
    requires check.requires(()),
    ensures match parent {
        None => out.is_err() && out->Err_0@ == "stage stream directory missing"@,
        Some(path) => if !state { out.is_err() && out->Err_0@ == "invalid stage stream directory"@ }
            else { match out {
                Ok(value) => path == value && check.ensures((),Ok::<(),String>(())),
                Err(e) => check.ensures((),Err::<(),String>(e)),
            } },
    },
{
    let Some(parent) = parent else { return Err("stage stream directory missing".to_string()); };
    if !state { return Err("invalid stage stream directory".to_string()); }
    check()?;
    Ok(parent)
}

pub fn recovery_directory(value: StageDirectory) -> (out: Result<String,&'static str>)
    ensures match value {
        StageDirectory::Single(path) => out.is_ok() && out->Ok_0@ == path@ + "/report.json"@,
        _ => out == Err("installed stage stream directory missing or ambiguous"),
    },
{
    match value {
        StageDirectory::Missing => recovered_report(0,None),
        StageDirectory::Single(path) => recovered_report(1,Some(path)),
        StageDirectory::Ambiguous => recovered_report(2,None),
    }
}

pub fn adopted_slot(reference:&str,adopted:&str,declared:Option<&str>) -> (out:Result<(),&'static str>)
    ensures out==if reference@==adopted@ || (declared.is_some() && declared.unwrap()@==adopted@) {Ok(())}
        else {Err("adopted slot differs from the original stage profile")},
{
    if stage_identifiers::equal_text(reference,adopted) {return Ok(());}
    if let Some(slot)=declared {
        if stage_identifiers::equal_text(slot,adopted) {return Ok(());}
    }
    Err("adopted slot differs from the original stage profile")
}

pub fn publication_record(record:&str,selected:&str,installed:bool,stage:bool)->(out:Result<(),&'static str>)
    ensures out==if record@==selected@ && installed && stage {Ok(())}
        else {Err("selected owner publication originals differ")},
{
    if !stage_identifiers::equal_text(record,selected) || !installed || !stage {
        return Err("selected owner publication originals differ");
    }
    Ok(())
}

pub fn selected_destination(slot:Option<&str>,reference:&str,count:usize)->(out:Result<(),&'static str>)
    ensures out==if count==1 && slot.is_some() && slot.unwrap()@==reference@ {Ok(())}
        else {Err("selected owner original producer destination differs")},
{
    if let Some(path)=slot {
        if count==1 && stage_identifiers::equal_text(path,reference) {return Ok(());}
    }
    Err("selected owner original producer destination differs")
}

pub fn recheck_selected<F:FnOnce()->Result<bool,String>>(before:&[u8],after:&[u8],read:F)
    -> (out:Result<(),String>)
    requires read.requires(()),
    ensures if before@!=after@ {
        out.is_err() && out->Err_0@=="selected owner or its original changed during qualification"@
    } else {
        (read.ensures((),Ok::<bool,String>(true)) && out==Ok(())) ||
        (out.is_err() && (read.ensures((),Err::<bool,String>(out->Err_0)) ||
            (read.ensures((),Ok::<bool,String>(false)) && out->Err_0@=="selected owner or its original changed during qualification"@)))
    },
{
    if !stage_identifiers::equal_bytes(before,after) || !read()? {
        return Err("selected owner or its original changed during qualification".to_string());
    }
    Ok(())
}

pub fn first_difference<'a,F:Fn(&'a str)->bool>(fields:&[&'a str],same:F) -> (out:Option<&'a str>)
    requires forall|i:int| 0<=i<fields.len() ==> same.requires((fields@[i],)),
    ensures match out {
        None=>forall|i:int| 0<=i<fields.len() ==> same.ensures((fields@[i],),true),
        Some(key)=> exists|j:int| 0<=j<fields.len() && fields@[j]==key && same.ensures((key,),false)
            && forall|i:int| 0<=i<j ==> same.ensures((fields@[i],),true),
    },
{
    let mut i=0;
    while i<fields.len()
        invariant i<=fields.len(),
            forall|j:int| 0<=j<fields.len() ==> same.requires((fields@[j],)),
            forall|j:int| 0<=j<i ==> same.ensures((fields@[j],),true),
        decreases fields.len()-i,
    {
        let field=fields[i];
        if !same(field) {
            assert(fields@[i as int]==field);
            return Some(field);
        }
        i+=1;
    }
    None
}


pub fn stage_origin<'a>(host:bool,expected:Option<&str>,source:Option<(Option<&'a str>,Option<&'a str>)>)
    -> (out:Result<Option<(&'a str,&'a str)>,&'static str>)
    ensures if !host {out==Err("owner stage producer belongs to another host")} else {match expected {
        None=>out==Ok(None),
        Some(id)=>match source {
            None=>out==Err("owner stage source is missing"),
            Some((None,_))=>out==Err("owner stage commit is missing"),
            Some((Some(commit),tree))=>if commit@!=id@ {out==Err("selected owner stage producer differs")}
                else {match tree {None=>out==Err("owner stage tree is missing"),Some(t)=>out==Ok(Some((commit,t)))}},
        },
    }},
{
    if !host {return Err("owner stage producer belongs to another host");}
    let Some(id)=expected else {return Ok(None);};
    let Some((commit,tree))=source else {return Err("owner stage source is missing");};
    let Some(commit)=commit else {return Err("owner stage commit is missing");};
    if !stage_identifiers::equal_text(commit,id) {return Err("selected owner stage producer differs");}
    let Some(tree)=tree else {return Err("owner stage tree is missing");};
    Ok(Some((commit,tree)))
}

pub fn owner_revision<'a>(source:Option<(Option<&'a str>,Option<&'a str>)>)
    -> (out:Result<(&'a str,&'a str),&'static str>)
    ensures out==match source {
        None=>Err("owner producer source is missing"),
        Some((None,_))=>Err("owner producer commit is missing"),
        Some((_,None))=>Err("owner producer tree is missing"),
        Some((Some(c),Some(t)))=>Ok((c,t)),
    },
{
    let Some((commit,tree))=source else {return Err("owner producer source is missing");};
    let Some(commit)=commit else {return Err("owner producer commit is missing");};
    let Some(tree)=tree else {return Err("owner producer tree is missing");};
    Ok((commit,tree))
}

pub fn retained_stage(actual:(&str,&str,u64),expected:(&str,&str,u64)) -> (out:Result<(),&'static str>)
    ensures out==if actual.0@==expected.0@ && actual.1@==expected.1@ && actual.2==expected.2 {Ok(())}
        else {Err("retained owner stage changed")},
{
    if !stage_identifiers::equal_text(actual.0,expected.0)
        || !stage_identifiers::equal_text(actual.1,expected.1) || actual.2!=expected.2 {
        return Err("retained owner stage changed");
    }
    Ok(())
}

pub fn selected_owner(actual: (&str,&str,u64), previous: (&str,&str,u64))
    -> (out: Result<(),&'static str>)
    ensures out == if actual.0@ == previous.0@ && actual.1@ == previous.1@ && actual.2 == previous.2 {
        Ok(())
    } else { Err("selected owner changed during construction") },
{
    if retained_stage(actual, previous).is_err() {
        return Err("selected owner changed during construction");
    }
    Ok(())
}

pub fn recover_from_report<F>(
    host: bool, passed: bool, commit: Option<&str>, adopted: &str, recover: F,
) -> (out: Result<String,String>)
    where F: FnOnce() -> Result<String,String>,
    requires recover.requires(()),
    ensures if host && passed && commit.is_some() && commit->Some_0@ == adopted@ {
        recover.ensures((),out)
    } else {
        out.is_err() && out->Err_0@ == "installed report does not belong to the adopted stage"@
    },
{
    if !recovery_report(host, passed, commit, adopted) {
        return Err("installed report does not belong to the adopted stage".to_string());
    }
    recover()
}

pub fn staged_copy(source_stable:bool, built:(&str,u64), copied:(&str,u64)) -> (out:Result<(),&'static str>)
    ensures out==if source_stable && built.0@==copied.0@ && built.1==copied.1 {Ok(())}
        else {Err("built owner changed during staging")},
{
    if !source_stable || !stage_identifiers::equal_text(copied.0,built.0) || copied.1!=built.1 {
        return Err("built owner changed during staging");
    }
    Ok(())
}

pub fn stage_digest<F:FnOnce()->String>(expected:Option<&str>,hash:F)-> (out:Result<(),&'static str>)
    requires hash.requires(()),
    ensures match expected {
        None=>out==Ok(()),
        Some(id)=>exists|h:String| #[trigger] hash.ensures((),h)
            && out==if h@==id@ {Ok(())} else {Err("owner stage original report differs")},
    },
{
    if let Some(id)=expected {
        let digest=hash();
        assert(hash.ensures((),digest));
        if !stage_identifiers::equal_text(digest.as_str(),id) {return Err("owner stage original report differs");}
    }
    Ok(())
}


/// A linked checkout may replace a private executable. A missing coordinator
/// observation is an error even when the local target is absent.
pub fn shared_target<F,S>(main: bool, current: Option<(&str,&str)>, coordinator: F, source: S)
    -> (out: Result<(),String>)
    where F: FnOnce() -> Result<String,String>, S: FnOnce() -> Result<String,String>,
    requires coordinator.requires(()), source.requires(()),
    ensures
        (!main && out.is_err() && coordinator.ensures((),Err::<String,String>(out->Err_0)))
        || (!main && out == Ok(()) && exists|id:String| #[trigger] coordinator.ensures((),Ok::<String,String>(id))
            && (current.is_none() || current.unwrap().0@ != id@))
        || ((main || (current.is_some() && exists|id:String| #[trigger] coordinator.ensures((),Ok::<String,String>(id))
                && current.unwrap().0@ == id@)) && match current {
            None => out.is_err() && out->Err_0@ == "changed lifecycle executable requires exclusive owner deployment"@,
            Some((_,digest)) => (out.is_err() && source.ensures((),Err::<String,String>(out->Err_0)))
                || exists|new:String| #[trigger] source.ensures((),Ok::<String,String>(new))
                    && if new@ == digest@ { out == Ok(()) }
                       else { out.is_err() && out->Err_0@ == "changed lifecycle executable requires exclusive owner deployment"@ },
        }),
{
    if !main {
        let selected = coordinator()?;
        match current {
            None => return Ok(()),
            Some((id,_)) => if !stage_identifiers::equal_text(id,&selected) { return Ok(()); },
        }
    }
    if let Some((_,digest)) = current {
        if stage_identifiers::equal_text(&source()?,digest) { return Ok(()); }
    }
    Err("changed lifecycle executable requires exclusive owner deployment".to_string())
}

pub fn shared_install<A,C,D,L>(bound: bool, anchor: C, destination: D, check: L)
    -> (out: Result<(),String>)
    where C: FnOnce() -> Result<A,String>, D: FnOnce() -> Result<bool,String>, L: FnOnce(A) -> Result<(),String>,
    requires anchor.requires(()), destination.requires(()), forall|a:A| check.requires((a,)),
    ensures if !bound { out == Ok(()) } else {
        (out.is_err() && anchor.ensures((),Err::<A,String>(out->Err_0)))
        || exists|a:A| #[trigger] anchor.ensures((),Ok::<A,String>(a)) && (
            (out.is_err() && destination.ensures((),Err::<bool,String>(out->Err_0)))
            || (destination.ensures((),Ok::<bool,String>(false)) && out.is_err()
                && out->Err_0@ == "lifecycle install destination differs from participation"@)
            || (destination.ensures((),Ok::<bool,String>(true)) && check.ensures((a,),out))
        )
    },
{
    if !bound { return Ok(()); }
    let root = anchor()?;
    if !destination()? { return Err("lifecycle install destination differs from participation".to_string()); }
    check(root)
}


pub fn inventory_record(raw: &[u8]) -> (first: &[u8])
    ensures first.len() <= raw.len(), first@ == raw@.take(first.len() as int),
        forall|i:int| 0 <= i < first.len() ==> first@[i] != 0,
        first.len() < raw.len() ==> raw@[first.len() as int] == 0,
{
    let mut end = 0;
    while end < raw.len() && raw[end] != 0
        invariant end <= raw.len(), forall|i:int| 0 <= i < end ==> raw@[i] != 0,
        decreases raw.len()-end,
    { end += 1; }
    let (first,_) = raw.split_at(end);
    assert(first@ =~= raw@.take(end as int));
    first
}

pub fn current_target<T,E,F: FnOnce() -> Result<T,E>>(present: bool, read: F)
    -> (out: Result<Option<T>,E>)
    requires read.requires(()),
    ensures if !present { out == Ok(None) } else {
        match out {
            Err(e) => read.ensures((),Err::<T,E>(e)),
            Ok(value) => value.is_some() && read.ensures((),Ok::<T,E>(value->Some_0)),
        }
    },
{
    if !present { return Ok(None); }
    Ok(Some(read()?))
}

pub fn adoption_search(value: Option<Option<&str>>) -> (out: Result<Option<&str>,&'static str>)
    ensures out == match value {
        None => Ok(None), Some(None) => Err("non UTF-8 PATH"), Some(Some(path)) => Ok(Some(path)),
    },
{
    match value {
        None => Ok(None), Some(None) => Err("non UTF-8 PATH"), Some(Some(path)) => Ok(Some(path)),
    }
}

pub fn protect_stage<E,D: FnOnce() -> Result<(),E>,R: FnOnce() -> Result<(),E>>(
    publishing: bool, diagnostic: D, register: R,
) -> (out: Result<(),E>)
    requires diagnostic.requires(()), register.requires(()),
    ensures if !publishing { out == Ok(()) } else {
        (out.is_err() && diagnostic.ensures((),out)) ||
        (diagnostic.ensures((),Ok::<(),E>(())) && register.ensures((),out))
    },
{
    if !publishing { return Ok(()); }
    diagnostic()?;
    register()
}

/// Git worktree list --porcelain -z starts with the coordinator, possibly non-UTF-8.
pub fn inventory_root(first: &[u8]) -> (path: Result<&[u8], &'static str>)
    ensures ({
        let prefix = b"worktree "@;
        let record = prefix.len() <= first.len() && first@.take(prefix.len() as int) == prefix;
        if !record { path == Err("coordinator Git inventory is missing") }
        else if first.len() == prefix.len() || first@[prefix.len() as int] != 47 {
            path == Err("coordinator Git root must be absolute")
        } else { path.is_ok() && path->Ok_0@ == first@.skip(prefix.len() as int) }
    }),
{
    let prefix = b"worktree ";
    if first.len() < prefix.len() { return Err("coordinator Git inventory is missing"); }
    let (start, path) = first.split_at(prefix.len());
    proof {
        assert(start@ =~= first@.take(prefix.len() as int));
        assert(path@ =~= first@.skip(prefix.len() as int));
    }
    if !stage_identifiers::equal_bytes(start, prefix) {
        return Err("coordinator Git inventory is missing");
    }
    if path.len() == 0 || path[0] != b'/' { return Err("coordinator Git root must be absolute"); }
    Ok(path)
}

pub fn bind_observation(
    identity: String, after: &str, initial: (u64,i64,i64), observed: (u64,i64,i64),
    digest: String, size: u64,
) -> (out: Result<(String,String,u64),&'static str>)
    ensures out == if identity@ == after@ && initial == observed && size == observed.0 {
        Ok((identity,digest,size))
    } else { Err("owner executable changed during observation") },
{
    if !stable_file(&identity, after, initial, observed, size) {
        return Err("owner executable changed during observation");
    }
    Ok((identity,digest,size))
}

pub fn stable_file(before: &str, after: &str, initial: (u64,i64,i64), observed: (u64,i64,i64), size: u64)
    -> (valid: bool)
    ensures valid == (before@ == after@ && initial == observed && size == observed.0),
{
    stage_identifiers::equal_text(before,after)
        && initial.0 == observed.0 && initial.1 == observed.1 && initial.2 == observed.2
        && size == observed.0
}

/// Only an absent or replaced rotating slot can use the installed report.
#[derive(Debug,PartialEq,Eq)]
pub enum StageSource { Retained, Slot, Recover }

pub fn stage_source<E, P, R>(rotating: bool, expected: &str, locate: P, read: R)
    -> (out: Result<StageSource,E>)
    where P: FnOnce() -> Result<bool,E>, R: FnOnce() -> Result<String,E>,
    requires locate.requires(()), read.requires(()),
    ensures if !rotating { out == Ok(StageSource::Retained) } else {
        (out.is_err() && locate.ensures((),Err::<bool,E>(out->Err_0)))
        || (locate.ensures((),Ok::<bool,E>(false)) && out == Ok(StageSource::Recover))
        || (locate.ensures((),Ok::<bool,E>(true)) && (
            (out.is_err() && read.ensures((),Err::<String,E>(out->Err_0)))
            || exists|digest:String| #[trigger] read.ensures((),Ok::<String,E>(digest))
                && out == if digest@ == expected@ { Ok(StageSource::Slot) } else { Ok(StageSource::Recover) }
        ))
    },
{
    if !rotating { return Ok(StageSource::Retained); }
    if locate()? && stage_identifiers::equal_text(&read()?, expected) { Ok(StageSource::Slot) }
    else { Ok(StageSource::Recover) }
}

pub fn recovery_report(host: bool, passed: bool, commit: Option<&str>, adopted: &str) -> (accept: bool)
    ensures accept == (host && passed && commit.is_some() && commit.unwrap()@ == adopted@),
{
    host && passed && match commit {
        Some(id) => stage_identifiers::equal_text(id,adopted),
        None => false,
    }
}

/// Reuse is optional only until the coordinator supplies an adoption.
pub fn reuse_candidate<T, C, A>(requested: bool, coordinator: C, adoption: A, commit: Option<&str>)
    -> (out: Result<Option<T>, String>)
    where C: FnOnce() -> Result<bool,String>, A: FnOnce() -> Result<Option<(T,String)>,String>,
    requires coordinator.requires(()), adoption.requires(()),
    ensures if !requested { out == Ok(None) } else {
        (out == Ok(None) && coordinator.ensures((), Ok::<bool,String>(false)))
        || (out.is_err() && coordinator.ensures((), Err::<bool,String>(out->Err_0)))
        || (coordinator.ensures((), Ok::<bool,String>(true)) && (
            (out == Ok(None) && adoption.ensures((), Ok::<Option<(T,String)>,String>(None)))
            || (out.is_err() && adoption.ensures((), Err::<Option<(T,String)>,String>(out->Err_0)))
            || exists|item:T, id:String| #[trigger] adoption.ensures((), Ok::<Option<(T,String)>,String>(Some((item,id))))
                && if commit.is_some() && commit.unwrap()@ == id@ { out == Ok(Some(item)) }
                    else { out.is_err() && out->Err_0@ == "owner construction must belong to the current candidate"@ }
        ))
    },
{
    if !requested || !coordinator()? { return Ok(None); }
    let Some((item,id)) = adoption()? else { return Ok(None); };
    if let Some(expected) = commit {
        if stage_identifiers::equal_text(&id, expected) { return Ok(Some(item)); }
    }
    Err("owner construction must belong to the current candidate".to_string())
}

/// A query error or a failed publication check never permits the legacy report.
pub fn qualify_original<A, T, E, P, R>(query: Result<Option<A>,E>, published: P, report: R)
    -> (out: Result<T,E>)
    where P: FnOnce(A) -> Result<T,E>, R: FnOnce() -> Result<T,E>,
    requires forall|a:A| published.requires((a,)), report.requires(()),
    ensures match query {
        Err(e) => out == Err(e),
        Ok(Some(a)) => published.ensures((a,),out),
        Ok(None) => report.ensures((),out),
    },
{
    match query? {
        Some(adoption) => published(adoption),
        None => report(),
    }
}

pub fn capabilities<D: FnOnce() -> Result<bool,String>>(bound: bool, descriptors: D)
    -> (out: Result<(),String>)
    requires descriptors.requires(()),
    ensures (bound && descriptors.ensures((),Ok::<bool,String>(true)) && out == Ok(()))
        || (bound && out.is_err() && descriptors.ensures((),Err::<bool,String>(out->Err_0)))
        || ((!bound || descriptors.ensures((),Ok::<bool,String>(false))) && out.is_err()
            && out->Err_0@ == "owner operation requires original ownership descriptors and host binding"@),
{
    if !bound || !descriptors()? {
        Err("owner operation requires original ownership descriptors and host binding".to_string())
    } else { Ok(()) }
}

pub fn adoption_args<'a>(root: &'a str, selected: &'a str, installed: bool, commit: Option<&'a str>)
    -> (args: Vec<&'a str>)
    ensures args.len() == if !installed { 3usize } else if commit.is_some() { 5 } else { 4 },
        args@[0]@ == "adopted-owner-v1"@, args@[1] == root, args@[2] == selected,
        installed ==> args@[3]@ == "--if-installed"@,
        installed && commit.is_some() ==> args@[4] == commit.unwrap(),
{
    let mut args = Vec::new();
    args.push("adopted-owner-v1");
    args.push(root);
    args.push(selected);
    if installed {
        args.push("--if-installed");
        if let Some(id) = commit { args.push(id); }
    }
    args
}

pub fn query_reply<T,E,F: FnOnce() -> E,D: FnOnce() -> Result<T,E>>(
    success: bool, failure: F, decode: D,
) -> (out: Result<T,E>)
    requires failure.requires(()), decode.requires(()),
    ensures if success { decode.ensures((),out) }
        else { out.is_err() && failure.ensures((),out->Err_0) },
{
    if success { decode() } else { Err(failure()) }
}

pub fn stage_reuse_matches(path: &str, digest: &str, adopted_path: &str, adopted_digest: &str) -> (matches: bool)
    ensures matches == (path@ == adopted_path@ && digest@ == adopted_digest@),
{
    stage_identifiers::equal_text(path, adopted_path) && stage_identifiers::equal_text(digest, adopted_digest)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, sha256};
#[cfg(not(verus_keep_ghost))]
use crate::{
    bindings::{Environment, NativePlatform},
    construction::Report,
    profile::{self, Profile},
    source, verified_bindings as policy,
};
#[cfg(not(verus_keep_ghost))]
use crate::{codec::decode, retention};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub const STAGES: &str = ".chrono-harness/bin/owner-stages/";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b43c269929f1e3f0621a0d92235a6cd60e1059c5a6c4e4a074837cd310c1c30 Capture the Git worktree query and supply stdout bytes to inventory_record and inventory_root.
pub fn coordinator_root(
    root: &Path,
    profile: &Profile,
    environment: &Environment,
) -> Result<PathBuf, String> {
    let mut command = crate::bindings::command(
        root,
        Path::new(&profile.participation.git),
        &[
            "--no-optional-locks",
            "worktree",
            "list",
            "--porcelain",
            "-z",
        ],
        environment,
    )?;
    let output = command.output().map_err(|error| error.to_string())?;
    query_reply(
        output.status.success(),
        || {
            format!(
                "coordinator Git inventory failed: {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            )
        },
        || {
            use std::os::unix::ffi::OsStrExt;
            let first = inventory_record(&output.stdout);
            Ok(PathBuf::from(OsStr::from_bytes(inventory_root(first)?)))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 58b59ac337a084233ecd8d3e5eb71aa99e14747a14d1fc5190da7f65823f923b Supply native presence and binding observations to shared_install, current_target and shared_target.
pub fn check_shared_install(
    root: &Path,
    environment: &Environment,
    profile: &Profile,
    source: &Path,
    target: &Path,
) -> Result<(), String> {
    let program = &profile.participation.program;
    shared_install(
        environment
            .get(OsStr::new("CHRONO_WORKTREE_BOOTSTRAP"))
            .map(Path::new)
            == Some(root),
        || coordinator_root(root, profile, environment),
        || profile::path(root, program, b".chrono-harness/bin/").map(|local| target == local),
        |anchor| {
            let current = current_target(target.exists(), || file_binding(target))?;
            shared_target(
                anchor == root,
                current
                    .as_ref()
                    .map(|b| (b.identity.as_str(), b.sha256.as_str())),
                || {
                    file_binding(&profile::path(&anchor, program, b".chrono-harness/bin/")?)
                        .map(|b| b.identity)
                },
                || file_binding(source).map(|b| b.sha256),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
pub struct Reuse {
    pub operations: BTreeMap<String, crate::execution::Operation>,
    pub source: Option<PathBuf>,
}

/// 原操作只沿用当前 adoption 指向的原始构建，保留 PID、退出和两流，不伪造第二次执行。
#[cfg(not(verus_keep_ghost))]
// verus-boundary b70bc743d29c28aff36d782bb3c3409bc569766736b5f36f1c9031f04b7f5fda Read adoption, policy and tool maps for reuse_or_build, first_difference, require_same and reuse_row.
pub fn reuse_construction(
    root: &Path,
    environment: &Environment,
    native: &NativePlatform,
    profile: &Profile,
    result: &Report,
    observed: &source::SourceObservation,
) -> Result<Reuse, String> {
    let candidate = reuse_candidate(
        !profile.reuse_owner_operations.is_empty(),
        || coordinator_root(root, profile, environment).map(|path| path == root),
        || {
            adopted_owner(
                root,
                environment,
                &profile.participation.program,
                false,
                None,
            )
            .map(|item| {
                item.map(|a| {
                    let id = a.source_commit.clone();
                    (a, id)
                })
            })
        },
        observed.commit.as_deref(),
    );
    reuse_or_build(
        candidate,
        || Reuse {
            operations: BTreeMap::new(),
            source: None,
        },
        |adoption| {
            let qualification = qualified_publication(
                root,
                environment,
                native,
                &adoption,
                &profile.participation.program,
                profile
                    .report_path
                    .as_deref()
                    .ok_or("owner construction requires a current report path")?,
            )?;
            let qualified = stage_report(
                root,
                environment,
                native,
                &qualification.path,
                Some(&qualification.sha256),
                None,
                qualification.report_slot.as_deref(),
            )?;
            let previous =
                serde_json::to_value(&qualified.profile).map_err(|error| error.to_string())?;
            let candidate = serde_json::to_value(profile).map_err(|error| error.to_string())?;
            require_same(
                first_difference(
                    &[
                        "projects",
                        "rust_toolchain",
                        "rust_incremental",
                        "require_tool_bindings",
                        "tool_bindings_registry",
                        "host_environment",
                        "environment",
                    ],
                    |field| previous.get(field) == candidate.get(field),
                ),
                |field| format!("owner construction selection differs: {field}"),
            )?;
            let original =
                serde_json::to_value(&qualified.report).map_err(|error| error.to_string())?;
            let actual = serde_json::to_value(result).map_err(|error| error.to_string())?;
            require_same(
                first_difference(
                    &[
                        "environment",
                        "executables",
                        "selection",
                        "versions",
                        "host_environment",
                    ],
                    |field| original.get(field) == actual.get(field),
                ),
                |field| format!("owner construction observation differs: {field}"),
            )?;
            let mut rows: BTreeMap<_, _> = qualified
                .report
                .operations
                .into_iter()
                .map(|row| (row.operation.clone(), row))
                .collect();
            let mut reused = BTreeMap::new();
            for name in &profile.reuse_owner_operations {
                let mut row = reuse_row(
                    rows.remove(name),
                    |row| qualified.profile.tools.get(&row.tool) == profile.tools.get(&row.tool),
                    |row| format!("owner construction selection differs: tool {}", row.tool),
                )?;
                row.reused_from = Some(crate::execution::StreamOrigin {
                    path: qualification.path.clone(),
                    sha256: qualification.sha256.clone(),
                });
                reused.insert(name.clone(), row);
            }
            let source = profile::path(root, &qualified.stage.staged.path, STAGES.as_bytes())?;
            Ok(Reuse {
                operations: reused,
                source: Some(source),
            })
        },
    )
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Reference {
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Serialize)]
#[cfg(not(verus_keep_ghost))]
pub struct ProducerSource {
    pub commit: String,
    pub tree: String,
}

#[derive(Debug, Serialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Qualification {
    pub schema: &'static str,
    pub path: String,
    pub sha256: String,
    pub source: ProducerSource,
    pub selected: Binding,
    #[serde(skip)]
    pub(crate) report_slot: Option<String>,
}

/// Executable observation recorded by the bootstrap stage producer.
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub identity: String,
    pub sha256: String,
    pub size: u64,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Staged {
    pub path: String,
    identity: String,
    sha256: String,
    size: u64,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stage {
    selected: String,
    previous: Binding,
    pub staged: Staged,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Adoption {
    source_commit: String,
    stage_result: String,
    stage_sha256: String,
    installed: Binding,
    stage: Stage,
    report_slot: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8d999d3fb8320f1ecaa5d709854a075d1479c058bf2383f0700ca07c5adf85c Supply PATH, native owner arguments and captured JSON to adoption_search, adoption_args and query_reply.
pub(crate) fn adopted_owner(
    root: &Path,
    environment: &Environment,
    selected: &str,
    if_installed: bool,
    commit: Option<&str>,
) -> Result<Option<Adoption>, String> {
    let path = adoption_search(
        environment
            .get(OsStr::new("PATH"))
            .map(|value| value.to_str()),
    )?;
    let program = crate::files::resolve_program(root, "chrono-worktree", path)?;
    let args = adoption_args(
        root.to_str().ok_or("non UTF-8 host root")?,
        selected,
        if_installed,
        commit,
    );
    let output = crate::bindings::capture(root, &program, &args, environment)?;
    query_reply(
        output.status.success(),
        || {
            format!(
                "owner adoption query {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            )
        },
        || decode(&output.stdout),
    )
}

#[cfg(not(verus_keep_ghost))]
pub struct QualifiedStage {
    pub report: Report,
    pub profile: Profile,
    pub stage: Stage,
    pub raw: Vec<u8>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d5cee9efd46e6de68c01b3bb440e2514074c237baab8c0751c21ebdf3dbc48ad Observe device, inode, digest, length and native timestamps for bind_observation.
pub fn file_binding(path: &Path) -> Result<Binding, String> {
    let identity = crate::files::identity(path)?;
    let before = fs::metadata(path).map_err(|error| error.to_string())?;
    let (digest, size) = file_identity(path)?;
    let after = fs::metadata(path).map_err(|error| error.to_string())?;
    let stamp = |metadata: &fs::Metadata| (metadata.len(), metadata.mtime(), metadata.mtime_nsec());
    let (identity, digest, size) = bind_observation(
        identity,
        &crate::files::identity(path)?,
        stamp(&before),
        stamp(&after),
        digest,
        size,
    )?;
    Ok(Binding {
        identity,
        sha256: digest,
        size,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c118e007b94054ba8f0209ce573f7372cc492f51f2a75ee7db15860f79bf8613 Supply the host environment path and original descriptor probe to capabilities.
pub fn require_capabilities(root: &Path, environment: &Environment) -> Result<(), String> {
    capabilities(
        environment
            .get(OsStr::new("CHRONO_WORKTREE_BOOTSTRAP"))
            .map(Path::new)
            == Some(root),
        crate::descriptors::available,
    )
}

/// 只构造独立 stage，不改选中 owner；独占发布仍由原 Rust 生命周期入口执行。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 189b8ebcabf9a16d684fab60a86deb81d747fa68049acc3a7be9f6cf03c4d32a Supply filesystem observations, diagnostic registration and publication to selected_owner, protect_stage, write_destination and staged_copy.
pub fn stage(
    root: &Path,
    environment: &Environment,
    profile: &Profile,
    previous: &Binding,
    report_directory: &str,
) -> Result<Stage, String> {
    require_capabilities(root, environment)?;
    let declaration = profile
        .owner_stage
        .as_ref()
        .ok_or("owner stage declaration is missing")?;
    let selected = profile::path(root, &declaration.selected, b".chrono-harness/bin/")?;
    let actual = file_binding(&selected)?;
    selected_owner(
        (&actual.identity, &actual.sha256, actual.size),
        (&previous.identity, &previous.sha256, previous.size),
    )?;
    let source = profile::path(root, &declaration.source, b"")?;
    let before = file_binding(&source)?;
    let parent = profile::path(root, STAGES.trim_end_matches('/'), b".chrono-harness/bin/")?;
    fs::create_dir_all(&parent).map_err(|error| error.to_string())?;
    let scope = retention::scope(root)?;
    let (directory, publication) = scope.create(
        root,
        &parent,
        "stage-",
        "bootstrap-owner-stage",
        serde_json::json!({"stage":"construction","publication":"not-established"}),
    )?;
    let relative = directory
        .strip_prefix(root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("non UTF-8 owner stage")?;
    // The live construction report owns this stage before any writer can release it.
    protect_stage(
        publication.is_some(),
        || scope.diagnostic(relative),
        || scope.dependencies(report_directory, &[relative.into()]),
    )?;
    let target = directory.join("chrono-worktree");
    crate::lifecycle::write_destination(
        publication.as_ref(),
        |publication| publication.copy_file(&source, &target),
        || {
            fs::copy(&source, &target)
                .map(|_| ())
                .map_err(|e| e.to_string())
        },
    )?;
    fs::set_permissions(&target, fs::Permissions::from_mode(0o755))
        .map_err(|error| error.to_string())?;
    let staged = file_binding(&target)?;
    staged_copy(
        file_binding(&source)? == before,
        (&before.sha256, before.size),
        (&staged.sha256, staged.size),
    )?;
    Ok(Stage {
        selected: declaration.selected.clone(),
        previous: previous.clone(),
        staged: Staged {
            path: target
                .strip_prefix(root)
                .map_err(|error| error.to_string())?
                .to_str()
                .ok_or("non UTF-8 owner stage")?
                .into(),
            identity: staged.identity,
            sha256: staged.sha256,
            size: staged.size,
        },
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 644f8b8e1d7d36f3b4d33841a6b1654e670fecf0c2cb18703952230e04d7af39 Read and decode producer files for stage_origin, stage_inputs, stage_declaration and retained_stage.
pub fn stage_report(
    root: &Path,
    environment: &Environment,
    native: &NativePlatform,
    reference: &str,
    expected_sha: Option<&str>,
    producer_commit: Option<&str>,
    report_slot: Option<&str>,
) -> Result<QualifiedStage, String> {
    let raw = profile::read_original(
        root,
        reference,
        b".chrono-harness/state/bootstrap-",
        report_slot,
    )?;
    stage_digest(expected_sha, || sha256(&raw))?;
    let decoded: Report = decode(&raw)?;
    let origin = stage_origin(
        Path::new(&decoded.host_root) == root,
        producer_commit,
        decoded
            .source
            .as_ref()
            .map(|s| (s.commit.as_deref(), s.tree.as_deref())),
    )?;
    type ReadStage<'a> = Box<dyn Fn(&str) -> Result<Vec<u8>, String> + 'a>;
    let (observed, input) = stage_inputs(
        origin,
        |commit, tree| {
            let fixed = source::Committed::new(root, environment, commit, tree)?;
            let observed = fixed.observation();
            let input: ReadStage<'_> = Box::new(move |path| fixed.read(path));
            Ok((observed, input))
        },
        || {
            let input: ReadStage<'_> =
                Box::new(|path| profile::read(root, path, b".chrono-harness/"));
            (source::observe(root, environment), input)
        },
    )?;
    let producer = crate::original::Producer::read(&decoded.config, native, &input)?;
    let report = producer.validate(&raw, &observed, &|path| {
        profile::read_original(root, path, b".chrono-harness/state/", report_slot)
    })?;
    let stage: Stage = serde_json::from_value(
        report
            .owner_stage
            .clone()
            .ok_or("owner stage record is missing")?,
    )
    .map_err(|error| error.to_string())?;
    let declared = producer.profile.owner_stage.as_ref();
    stage_declaration(
        policy::owner_stage_input(
            report.installed.is_empty(),
            declared.is_some(),
            &stage.selected,
            declared.map(|item| item.selected.as_str()).unwrap_or(""),
        ),
        || policy::host_path(stage.selected.as_bytes(), b".chrono-harness/bin/"),
    )?;
    let staged = profile::path(root, &stage.staged.path, STAGES.as_bytes())?;
    let actual = file_binding(&staged)?;
    retained_stage(
        (&actual.identity, &actual.sha256, actual.size),
        (
            &stage.staged.identity,
            &stage.staged.sha256,
            stage.staged.size,
        ),
    )?;
    Ok(QualifiedStage {
        report,
        profile: producer.profile,
        stage,
        raw,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 531606dea76c3d90ba991ef61c7c00e17ea666bf15c9bd4e758018293571cd6f Pass optional source identifiers to owner_revision and encode the hash and selected binding.
fn qualification(
    reference: &str,
    raw: &[u8],
    report: &Report,
    selected: Binding,
    report_slot: Option<&str>,
) -> Result<Qualification, String> {
    let (commit, tree) = owner_revision(
        report
            .source
            .as_ref()
            .map(|s| (s.commit.as_deref(), s.tree.as_deref())),
    )?;
    Ok(Qualification {
        schema: "chrono-bootstrap-selected-original/v1",
        path: reference.into(),
        sha256: sha256(raw),
        source: ProducerSource {
            commit: commit.into(),
            tree: tree.into(),
        },
        selected,
        report_slot: report_slot.map(str::to_owned),
    })
}

// Older adoptions could name a rotating slot. The installed report's reused
// operations record the original stream paths and the exact stage digest.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6a1ea43c4efd594bce3a1f34fd74060587633b0fc0dfc8c6b7d75ae07d624db1 Supply slot observations, decoded operations and native path components to select_stage, recover_from_report, recovery_streams and recovery_path.
fn adopted_stage_source<'a>(
    root: &Path,
    adoption: &'a Adoption,
    installation_report: &'a str,
) -> Result<(String, &'a str), String> {
    let stage = Path::new(&adoption.stage_result);
    let state = Path::new(".chrono-harness/state");
    let source = stage_source(
        stage.parent() == Some(state),
        &adoption.stage_sha256,
        || {
            profile::path(
                root,
                &adoption.stage_result,
                b".chrono-harness/state/bootstrap-",
            )?
            .try_exists()
            .map_err(|e| e.to_string())
        },
        || {
            profile::read_original(
                root,
                &adoption.stage_result,
                b".chrono-harness/state/bootstrap-",
                Some(&adoption.stage_result),
            )
            .map(|raw| sha256(&raw))
        },
    );
    select_stage(
        source,
        &adoption.stage_result,
        &adoption.report_slot,
        installation_report,
        || {
            let report: Report = decode(&profile::read_original(
                root,
                installation_report,
                b".chrono-harness/state/",
                Some(installation_report),
            )?)?;
            recover_from_report(
                Path::new(&report.host_root) == root,
                matches!(report.status, policy::BuildStatus::Passed),
                report.source.as_ref().and_then(|s| s.commit.as_deref()),
                &adoption.source_commit,
                || {
                    let found = report.operations.iter().try_fold(
                        StageDirectory::Missing,
                        |before, row| {
                            recovery_streams(
                                before,
                                row.reused_from
                                    .as_ref()
                                    .map(|s| (s.path.as_str(), s.sha256.as_str())),
                                &adoption.stage_result,
                                &adoption.stage_sha256,
                                &row.stdout.path,
                                &row.stderr.path,
                                |stream| {
                                    let directory = stream.rsplit_once('/').map(|(dir, _)| dir);
                                    recovery_path(
                                        directory,
                                        directory.and_then(|dir| Path::new(dir).parent())
                                            == Some(state),
                                        || {
                                            profile::path(
                                                root,
                                                stream,
                                                b".chrono-harness/state/bootstrap-",
                                            )
                                            .map(|_| ())
                                        },
                                    )
                                },
                            )
                        },
                    )?;
                    Ok(recovery_directory(found)?)
                },
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8058f38fdf10209a4e0050a9c4af56c1d9e4b841ab367a87f842d5b0e22e29e5 Compare native installation and stage records with adopted_slot and publication_record.
pub(crate) fn qualified_publication(
    root: &Path,
    environment: &Environment,
    native: &NativePlatform,
    adoption: &Adoption,
    selected: &str,
    installation_report: &str,
) -> Result<Qualification, String> {
    let (reference, report_slot) = adopted_stage_source(root, adoption, installation_report)?;
    let qualified = stage_report(
        root,
        environment,
        native,
        &reference,
        Some(&adoption.stage_sha256),
        Some(&adoption.source_commit),
        Some(report_slot),
    )?;
    adopted_slot(
        &reference,
        &adoption.stage_result,
        qualified.profile.report_path.as_deref(),
    )?;
    let record = &qualified.stage;
    let selected_path = profile::path(root, selected, b".chrono-harness/bin/")?;
    let installed = file_binding(&selected_path)?;
    publication_record(
        &record.selected,
        selected,
        installed == adoption.installed,
        *record == adoption.stage,
    )?;
    qualification(
        &reference,
        &qualified.raw,
        &qualified.report,
        installed,
        Some(report_slot),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b39839e8698d929a9d9b60a1de25083354b21553de099b26c35bd61dd58a2f1 Read publication and installed file identities for qualify_original, installed_files and recheck_selected.
pub fn qualified_selected_original(
    root: &Path,
    environment: &Environment,
    native: &NativePlatform,
    reference: &str,
    selected: &str,
) -> Result<Qualification, String> {
    let selected_path = profile::path(root, selected, b".chrono-harness/bin/")?;
    let before = file_binding(&selected_path)?;
    qualify_original(
        adopted_owner(root, environment, selected, true, None),
        |adoption| qualified_publication(root, environment, native, &adoption, selected, reference),
        || {
            let raw = profile::read(root, reference, b".chrono-harness/state/")?;
            let report =
                crate::original::validate_fixed_execution(root, environment, native, &raw)?;
            let identity = report
                .source
                .as_ref()
                .ok_or("selected owner source is missing")?;
            let fixed = source::Committed::new(
                root,
                environment,
                identity
                    .commit
                    .as_deref()
                    .ok_or("selected owner commit is missing")?,
                identity
                    .tree
                    .as_deref()
                    .ok_or("selected owner tree is missing")?,
            )?;
            let config = Profile::parse(&fixed.read(&report.config)?)?;
            selected_destination(
                config.report_path.as_deref(),
                reference,
                config
                    .install
                    .iter()
                    .filter(|item| item.destination == selected)
                    .count(),
            )?;
            let expected_paths = config
                .install
                .iter()
                .map(|item| item.destination.clone())
                .collect();
            let installed_paths = report
                .installed
                .iter()
                .map(|item| item.path.clone())
                .collect();
            installed_files(
                policy::text_list_equal(&installed_paths, &expected_paths),
                report.installed.len(),
                |i| {
                    let installed = &report.installed[i];
                    let actual = file_binding(&profile::path(
                        root,
                        &installed.path,
                        b".chrono-harness/bin/",
                    )?)?;
                    Ok(actual.sha256 == installed.sha256)
                },
            )?;
            recheck_selected(
                &raw,
                &profile::read(root, reference, b".chrono-harness/state/")?,
                || Ok(file_binding(&selected_path)? == before),
            )?;
            qualification(reference, &raw, &report, before, None)
        },
    )
}
