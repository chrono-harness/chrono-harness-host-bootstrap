//! Apply the hosted setup and installation checks in the order selected by the host.
use vstd::prelude::*;

verus! {
pub fn check_request<T,F:FnOnce(T)->u8>(request:Result<T,u8>,run:F) -> (status:u8)
    requires forall|request:T| run.requires((request,)),
    ensures match request { Err(code) => status == code, Ok(value) => run.ensures((value,),status) },
{
    match request { Err(code) => code, Ok(value) => run(value) }
}

pub open spec fn without_nuls(bytes: Seq<u8>) -> Seq<u8>
    decreases bytes.len(),
{
    if bytes.len() == 0 { Seq::empty() }
    else {
        let prior = without_nuls(bytes.drop_last());
        if bytes.last() == 0 { prior } else { prior.push(bytes.last()) }
    }
}

pub fn shell_bytes(bytes: &[u8]) -> (out: Vec<u8>)
    ensures out@ == without_nuls(bytes@),
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), out@ == without_nuls(bytes@.take(i as int)),
        decreases bytes.len() - i,
    {
        proof {
            let next = bytes@.take(i+1);
            assert(next.drop_last() =~= bytes@.take(i as int));
            assert(next.last() == bytes@[i as int]);
        }
        if bytes[i] != 0 { out.push(bytes[i]); }
        i += 1;
    }
    assert(bytes@.take(i as int) =~= bytes@);
    out
}

pub fn step_status(result: Result<(),u8>) -> (status:u8)
    ensures status == match result { Ok(()) => 0u8, Err(code) => code },
{
    match result { Ok(()) => 0, Err(code) => code }
}

pub fn platform_config(asset:&str, delegated:bool) -> (key:Option<&'static str>)
    ensures key == if delegated { None } else if asset@ == "linux-x64"@ {
        Some("linux-x86_64")
    } else { Some("macos-aarch64") },
{
    if delegated { None } else if super::equal_text(asset,"linux-x64") {
        Some("linux-x86_64")
    } else { Some("macos-aarch64") }
}

pub fn after_success<F:FnOnce()->Result<(),u8>>(first:Result<(),u8>,next:F) -> (out:Result<(),u8>)
    requires next.requires(()),
    ensures first.is_err() ==> out == first, first.is_ok() ==> next.ensures((),out),
{
    first?;
    next()
}

pub fn linux_packages<Q,U,P>(asset:&str, query:Q, install_uv:U, packages:P) -> (out:Result<(),u8>)
    where Q: FnOnce()->Result<bool,u8>, U: FnOnce()->Result<(),u8>, P: FnOnce()->Result<(),u8>,
    requires query.requires(()), install_uv.requires(()), packages.requires(()),
    ensures asset@ != "linux-x64"@ ==> out == Ok(()),
        asset@ == "linux-x64"@ ==> (
            (out.is_err() && query.ensures((),Err::<bool,u8>(out->Err_0)))
            || (query.ensures((),Ok::<bool,u8>(true)) && out.is_err() && install_uv.ensures((),out))
            || ((query.ensures((),Ok::<bool,u8>(false)) ||
                (query.ensures((),Ok::<bool,u8>(true)) && install_uv.ensures((),Ok::<(),u8>(()))))
                && packages.ensures((),out))),
{
    if !super::equal_text(asset,"linux-x64") { return Ok(()); }
    if query()? { install_uv()?; }
    packages()
}

pub fn upgrade_package<F:FnOnce()->Result<(),u8>>(expected:&[u8],installed:&[u8],upgrade:F)
    -> (out:Result<(),u8>)
    requires upgrade.requires(()),
    ensures expected@ == installed@ ==> out == Ok(()),
        expected@ != installed@ ==> upgrade.ensures((),out),
{
    if needs_package(expected,installed) { upgrade() } else { Ok(()) }
}

pub fn select_programs<T,M,Q,D>(symlink:bool, mkdir:M, query:Q, diagnostics:D, diagnostic:T)
    -> (out:Result<Vec<T>,Option<u8>>)
    where M:FnOnce()->u8, Q:FnOnce()->Result<Vec<T>,u8>, D:FnOnce()->bool,
    requires mkdir.requires(()), query.requires(()), diagnostics.requires(()),
    ensures match out {
        Err(None) => symlink,
        Err(Some(code)) => !symlink && ((code != 0 && mkdir.ensures((),code)) ||
            (mkdir.ensures((),0u8) && query.ensures((),Err::<Vec<T>,u8>(code)))),
        Ok(names) => !symlink && mkdir.ensures((),0u8) &&
            exists|tools:Vec<T>| #[trigger] query.ensures((),Ok::<Vec<T>,u8>(tools)) &&
                ((diagnostics.ensures((),true) && names@ == tools@.push(diagnostic))
                || (diagnostics.ensures((),false) && names@ == tools@)),
    },
{
    if symlink { return Err(None); }
    let made = mkdir();
    if made != 0 { return Err(Some(made)); }
    let mut names = match query() { Ok(v)=>v, Err(code)=>return Err(Some(code)) };
    let ghost original = names;
    assert(query.ensures((),Ok::<Vec<T>,u8>(original)));
    if diagnostics() { names.push(diagnostic); }
    Ok(names)
}

pub fn check_steps(count: usize) -> (steps: Vec<usize>)
    requires count < usize::MAX,
    ensures steps.len() == count + 1, forall|i:int| 0 <= i <= count ==> steps@[i] == i,
{
    let mut steps = Vec::new();
    let mut i = 0;
    while i <= count
        invariant count < usize::MAX, i <= count + 1, steps.len() == i,
            forall|j:int| 0 <= j < i ==> steps@[j] == j,
        decreases count + 1 - i,
    {
        steps.push(i);
        i += 1;
    }
    steps
}

pub fn check_step<F:FnOnce()->u8,G:FnOnce(usize)->u8>(index:usize,link:F,run:G)
    -> (status:u8)
    requires link.requires(()), forall|n:usize| run.requires((n,)),
    ensures index == 0 ==> link.ensures((),status),
        index > 0 ==> run.ensures((((index-1) as usize),),status),
{
    if index == 0 { link() } else {
        run(index-1)
    }
}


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

#[derive(Clone,Copy)]
pub enum Site { Bootstrap(usize), Check(usize) }

pub fn diagnostic_site(site:Site,macos:bool) -> (out:(&'static str,&'static str,usize))
    ensures match site {
        Site::Bootstrap(n) => out.0@ == ".chrono-harness/ci/bootstrap.sh"@ && out.2 == n,
        Site::Check(n) => out.0@ == ".chrono-harness/check-installation.sh"@ && out.2 == n,
    }, out.1@ == if macos { "line "@ } else { ""@ },
{
    let (file,line) = match site {
        Site::Bootstrap(n) => (".chrono-harness/ci/bootstrap.sh",n),
        Site::Check(n) => (".chrono-harness/check-installation.sh",n),
    };
    (file,if macos { "line " } else { "" },line)
}

pub fn shell_reason(macos:bool) -> (out:(u8,&'static str,&'static str))
    ensures out == if macos { (1u8,"unbound variable","") }
        else { (2u8,"parameter not set","cannot create ") },
{
    if macos { (shell_failure(macos),"unbound variable","") }
    else { (shell_failure(macos),"parameter not set","cannot create ") }
}

pub fn launch_reason(missing:bool, denied:bool, macos:bool) -> (out:(u8,Option<&'static str>))
    ensures out == if missing { (127u8,Some(if macos {"command not found"} else {"not found"})) }
        else if denied { (126u8,Some("Permission denied")) } else { (1u8,None) },
{
    let reason = if missing { Some(if macos { "command not found" } else { "not found" }) }
        else if denied { Some("Permission denied") } else { None };
    (launch_failure(missing,denied),reason)
}

pub fn capture_result<T,E,V,D:FnOnce(T)->(V,u8),F:FnOnce(E)->u8>(
    observation:Result<T,E>, empty:V, decode:D, error:F,
) -> (out:(V,u8))
    requires forall|t:T| decode.requires((t,)), forall|e:E| error.requires((e,)),
    ensures match observation {
        Err(e) => out.0 == empty && error.ensures((e,),out.1),
        Ok(t) => decode.ensures((t,),out),
    },
{
    match observation { Ok(t) => decode(t), Err(e) => (empty,error(e)) }
}

pub fn required_path<T,F:FnOnce()->u8>(observed:Option<(T,bool)>, nonempty:bool, missing:F)
    -> (out:Result<T,u8>)
    requires missing.requires(()),
    ensures match observed {
        Some((path,empty)) if !nonempty || !empty => out == Ok(path),
        _ => out.is_err() && missing.ensures((),out->Err_0),
    },
{
    match observed {
        Some((path,empty)) if !nonempty || !empty => Ok(path),
        _ => Err(missing()),
    }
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

pub fn install_argument<C,T,F:FnOnce(C,T)->C>(cmd:C, name:T, action:&Install, append:F) -> (out:C)
    requires append.requires((cmd,name)),
    ensures if action is Download { append.ensures((cmd,name),out) } else { out == cmd },
{
    if matches!(action, Install::Download) { append(cmd,name) } else { cmd }
}

pub fn locate_tool<T,F:FnOnce()->T,G:FnOnce()->Result<T,u8>>(name:&[u8], stage:F, which:G)
    -> (out:Result<T,u8>)
    requires stage.requires(()), which.requires(()),
    ensures if name@ == b"mise"@ && child_name(name@) {
        out.is_ok() && stage.ensures((),out->Ok_0)
    } else { which.ensures((),out) },
{
    if matches!(install_source(name), Install::Staged) { Ok(stage()) } else { which() }
}

pub fn link_result<T,F:FnOnce()->u8>(result:LinkResult<T,u8>, occupied:F) -> (out:Result<(),u8>)
    requires occupied.requires(()),
    ensures match result {
        LinkResult::Occupied(_) => out.is_err() && occupied.ensures((),out->Err_0),
        LinkResult::Lookup(code) => out == Err(code),
        LinkResult::Attempt(_,r) => out == r,
    },
{
    match result {
        LinkResult::Occupied(_) => Err(occupied()),
        LinkResult::Lookup(code) => Err(code),
        LinkResult::Attempt(_,r) => r,
    }
}

pub fn selection_error<F:FnOnce()->u8>(failure:Option<u8>, invalid:F) -> (out:u8)
    requires invalid.requires(()),
    ensures match failure { Some(code) => out == code, None => invalid.ensures((),out) },
{
    match failure { Some(code) => code, None => invalid() }
}

pub fn check_output<C,F:FnOnce(C)->C>(cmd:C, discard:bool, redirect:F) -> (out:C)
    requires redirect.requires((cmd,)),
    ensures if discard { redirect.ensures((cmd,),out) } else { out == cmd },
{
    if discard { redirect(cmd) } else { cmd }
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

pub fn perform_step<S,Prepare,PrepareUnique,Platform,LinuxPackages,Download,Checksum,Mode,Trust,Delegate,Select,Install,Bind,PublishDirectory,PublishBins>(
    state:S, step:Setup,
    prepare:Prepare,
    prepare_unique:PrepareUnique,
    platform:Platform,
    linux_packages:LinuxPackages,
    download:Download,
    checksum:Checksum,
    mode:Mode,
    trust:Trust,
    delegate:Delegate,
    select:Select,
    install:Install,
    bind:Bind,
    publish_directory:PublishDirectory,
    publish_bins:PublishBins,
) -> (out:Result<(),u8>)
    where Prepare:FnOnce(S)->Result<(),u8>,
          PrepareUnique:FnOnce(S)->Result<(),u8>,
          Platform:FnOnce(S)->Result<(),u8>,
          LinuxPackages:FnOnce(S)->Result<(),u8>,
          Download:FnOnce(S)->Result<(),u8>,
          Checksum:FnOnce(S)->Result<(),u8>,
          Mode:FnOnce(S)->Result<(),u8>,
          Trust:FnOnce(S)->Result<(),u8>,
          Delegate:FnOnce(S)->Result<(),u8>,
          Select:FnOnce(S)->Result<(),u8>,
          Install:FnOnce(S)->Result<(),u8>,
          Bind:FnOnce(S)->Result<(),u8>,
          PublishDirectory:FnOnce(S)->Result<(),u8>,
          PublishBins:FnOnce(S)->Result<(),u8>,
    requires prepare.requires((state,)),
        prepare_unique.requires((state,)),
        platform.requires((state,)),
        linux_packages.requires((state,)),
        download.requires((state,)),
        checksum.requires((state,)),
        mode.requires((state,)),
        trust.requires((state,)),
        delegate.requires((state,)),
        select.requires((state,)),
        install.requires((state,)),
        bind.requires((state,)),
        publish_directory.requires((state,)),
        publish_bins.requires((state,)),
    ensures match step {
        Setup::Prepare => prepare.ensures((state,),out),
        Setup::PrepareUnique => prepare_unique.ensures((state,),out),
        Setup::Platform => platform.ensures((state,),out),
        Setup::LinuxPackages => linux_packages.ensures((state,),out),
        Setup::Download => download.ensures((state,),out),
        Setup::Checksum => checksum.ensures((state,),out),
        Setup::Mode => mode.ensures((state,),out),
        Setup::Trust => trust.ensures((state,),out),
        Setup::Delegate => delegate.ensures((state,),out),
        Setup::Select => select.ensures((state,),out),
        Setup::Install => install.ensures((state,),out),
        Setup::Bind => bind.ensures((state,),out),
        Setup::PublishDirectory => publish_directory.ensures((state,),out),
        Setup::PublishBins => publish_bins.ensures((state,),out),
    },
{
    match step {
        Setup::Prepare => prepare(state),
        Setup::PrepareUnique => prepare_unique(state),
        Setup::Platform => platform(state),
        Setup::LinuxPackages => linux_packages(state),
        Setup::Download => download(state),
        Setup::Checksum => checksum(state),
        Setup::Mode => mode(state),
        Setup::Trust => trust(state),
        Setup::Delegate => delegate(state),
        Setup::Select => select(state),
        Setup::Install => install(state),
        Setup::Bind => bind(state),
        Setup::PublishDirectory => publish_directory(state),
        Setup::PublishBins => publish_bins(state),
    }
}

pub fn platform_setting<T,F:FnOnce(&'static str)->Result<T,u8>>(
    asset:&str, delegated:bool, load:F,
) -> (out:Result<Option<T>,u8>)
    requires forall|key:&'static str| load.requires((key,)),
    ensures if delegated { out == Ok(None) } else {
        let key = if asset@ == "linux-x64"@ { "linux-x86_64" } else { "macos-aarch64" };
        match out {
            Err(code) => load.ensures((key,),Err::<T,u8>(code)),
            Ok(Some(t)) => load.ensures((key,),Ok::<T,u8>(t)),
            Ok(None) => false,
        }
    },
{
    match platform_config(asset,delegated) {
        None => Ok(None),
        Some(key) => Ok(Some(load(key)?)),
    }
}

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
    use super::{Operations, Setup, delegated_steps, execute, setup_steps, success};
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

    use super::Site;
    use Site::{Bootstrap as At, Check as CheckAt};

    // Public sh callers consume the platform shell's diagnostics as well as its status.
    impl Site {
        // verus-boundary afc6e9a8b4b64ec00213acd6f400edd976f91fc122782927e624df18bf6a39c9 Render diagnostic_site with the public shell entry and native text.
        fn error(self, code: u8, text: impl std::fmt::Display) -> u8 {
            let (default, label, line) = super::diagnostic_site(self, cfg!(target_os = "macos"));
            let entry = env::var_os("CHRONO_PUBLIC_SH_ENTRY").unwrap_or_else(|| default.into());
            message(
                code,
                format_args!("{}: {label}{line}: {text}", entry.to_string_lossy()),
            )
        }
        // verus-boundary 03d7ecfce8a3b7dbb0bb07a3db095a9d8ad9e71cd5cf716a48d02fd22eede03f Format a missing OS variable using shell_reason.
        fn variable(self, name: &str) -> u8 {
            let (code, reason, _) = super::shell_reason(cfg!(target_os = "macos"));
            self.error(code, format_args!("{name}: {reason}"))
        }
        // verus-boundary bfec738d83ce0c1c386c094f967ff6d265a5af9474c9fab6f87637e810f27eb9 Format the OS path and stripped system error with the shell_reason prefix.
        fn redirect(self, path: &Path, error: io::Error) -> u8 {
            let (code, _, prefix) = super::shell_reason(cfg!(target_os = "macos"));
            let text = error.to_string();
            let reason = text.split(" (os error ").next().unwrap_or(&text);
            self.error(code, format_args!("{prefix}{}: {reason}", path.display()))
        }
        // verus-boundary d1d8c4b12266290838dbe86db484bd11c8324b0eacd0671670a151ab10ebc777 Supply OS launch errors to launch_reason and format the command text.
        fn spawn_error(self, cmd: &Command, error: io::Error) -> u8 {
            let program = cmd.get_program().to_string_lossy();
            let (code, reason) = super::launch_reason(
                error.kind() == io::ErrorKind::NotFound,
                error.kind() == io::ErrorKind::PermissionDenied,
                cfg!(target_os = "macos"),
            );
            let detail = reason
                .map(str::to_owned)
                .unwrap_or_else(|| error.to_string());
            self.error(code, format_args!("{program}: {detail}"))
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
    // verus-boundary 76d3b9d4494448abbffc0ef01c3ccc1937f5b6b9cb40b43d934512dceb1b589b Supply Command output, command_path_end and OS string conversion to capture_result.
    fn capture(site: Site, cmd: &mut Command) -> (OsString, u8) {
        super::capture_result(
            cmd.stdin(Stdio::inherit())
                .stderr(Stdio::inherit())
                .output(),
            OsString::new(),
            |output| {
                let end = command_path_end(&output.stdout);
                let text = super::shell_bytes(&output.stdout[..end]);
                (OsString::from_vec(text), code(output.status))
            },
            |error| site.spawn_error(cmd, error),
        )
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

    // verus-boundary 2430e54da100963f67d1202bc1d4ce4853eaecde2663242fb8af9baeee6ccb58 Open the environment path admitted by required_path for append.
    fn append_paths(site: Site) -> Result<File> {
        let path = super::required_path(
            env::var_os("GITHUB_PATH").map(|p| {
                let empty = p.is_empty();
                (p, empty)
            }),
            false,
            || site.variable("GITHUB_PATH"),
        )?;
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
        rustup_archive_cache: Option<PathBuf>,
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

        // verus-boundary bafd6c9938298cc71d7ef00a3b18b450e041df4e2ad030cefb894da83288710e Pass the native Actions temporary directory and emptiness probe to required_path.
        fn runner_temp(&self) -> Result<OsString> {
            super::required_path(
                env::var_os("RUNNER_TEMP").map(|p| {
                    let empty = p.is_empty();
                    (p, empty)
                }),
                true,
                || {
                    self.site(7, 5).error(
                        super::shell_failure(cfg!(target_os = "macos")),
                        "RUNNER_TEMP: missing Actions temporary directory",
                    )
                },
            )
        }

        // verus-boundary abf5e650bd031f55058d9d6366104ac9244991ed4aca76c764580678093f9436 Configure the mise process with the selected native PATH.
        fn manager(&self, args: &[&str]) -> Command {
            let mut cmd = command("mise", args);
            cmd.env("PATH", &self.search_path);
            cmd
        }

        // verus-boundary 1ce19013d2ffcd8c7e1f9a229f5646c72db8c93402cecaad02fb7a7114944ee2 Supply jq and dpkg observations and file, pipx and apt effects to linux_packages, upgrade_package and after_success.
        fn packages(&self) -> Result<()> {
            super::linux_packages(
                self.asset,
                || {
                    required(
                        At(18),
                        command("jq", &["-r", r#".tools[].id | select(. == "uv")"#])
                            .arg(&self.config),
                    )
                    .map(|uv| !uv.is_empty())
                },
                || {
                    super::after_success(
                        run(At(20), &mut command("pipx", &["install", "--force", "uv"])),
                        || {
                            run(
                                At(21),
                                command("pipx", &["environment", "--value", "PIPX_BIN_DIR"])
                                    .stdout(append_paths(At(21))?),
                            )
                        },
                    )
                },
                || {
                    let packages: Packages = read(&self.package_request)?;
                    let (installed, _) = capture(
                        At(24),
                        command("dpkg-query", &["-W", "-f=${Version}"])
                            .arg(&packages.query_package),
                    );
                    super::upgrade_package(
                        packages.version.as_bytes(),
                        installed.as_bytes(),
                        || {
                            let list = self.stage.join("binutils.list");
                            let mut file =
                                File::create(&list).map_err(|e| At(26).redirect(&list, e))?;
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
                            super::after_success(run(At(30), apt().arg("update")), || {
                                run(
                                    At(31),
                                    apt()
                                        .args([
                                            "install",
                                            "--yes",
                                            "--no-remove",
                                            "--no-install-recommends",
                                        ])
                                        .arg(format!(
                                            "{}={}",
                                            packages.install_package, packages.version
                                        )),
                                )
                            })
                        },
                    )
                },
            )
        }

        // verus-boundary 34c8a65f7c88355e14ab17a6c1a5e4abcd01c6765b7ec3af9a782a81145c85e4 Decode command output and render select_programs failures through selection_error.
        fn select(&mut self) -> Result<()> {
            self.programs = super::select_programs(
                Path::new(BIN).is_symlink(),
                || {
                    super::step_status(run(
                        At(41),
                        command("mkdir", &["-p", BIN]).env("PATH", &self.search_path),
                    ))
                },
                || {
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
                    Ok(programs
                        .as_bytes()
                        .split(|b| *b == b'\n')
                        .map(|p| OsStr::from_bytes(p).to_owned())
                        .collect())
                },
                || {
                    let mut diagnostics = command(
                        "jq",
                        &[
                            "-e",
                            r#".policy.execution_diagnostics == "chrono-log-stderr/v1""#,
                            ".chrono-harness/ci/check.json",
                        ],
                    );
                    run(
                        At(43),
                        diagnostics
                            .env("PATH", &self.search_path)
                            .stdout(Stdio::null()),
                    )
                    .is_ok()
                },
                format!("{BIN}/chrono-diagnostics").into(),
            )
            .map_err(|failure| {
                super::selection_error(failure, || {
                    message(1, format_args!("Invalid tool directory: {BIN}"))
                })
            })?;
            Ok(())
        }

        // verus-boundary 0ff55a0f77281d5617e9b47e4179b0c404367568a28ec72e7c8b06d3e5c30718 Supply archive preparation and the native mise install operation to after_success.
        fn install(&self) -> Result<()> {
            let seeded = self.rustup_archive_cache.as_ref().map_or(Ok(()), |cache| {
                crate::verified_bindings::rustup_archives::prepare(
                    &self.stage.join("mise"),
                    self.asset,
                    cache,
                )
                .map_err(|failure| {
                    message(
                        failure
                            .exit_code
                            .and_then(|code| u8::try_from(code).ok())
                            .unwrap_or(1),
                        failure.message,
                    )
                })
            });
            super::after_success(seeded, || self.install_tools())
        }

        // verus-boundary 251cc33a21d517c69abfbab7a216e94765c5c2c493de98daf6ac844467facb43 Supply registered OS names to plan_tools and append the ordered install_argument selections.
        fn install_tools(&self) -> Result<()> {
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
            crate::construction::execute_ordered(
                plan.len(),
                &mut crate::construction::NativeSteps(|i: usize| {
                    super::install_argument(&mut cmd, names[i], &plan[i], |cmd, name| {
                        let mut tool = OsString::from("http:");
                        tool.push(OsStr::from_bytes(name));
                        cmd.arg(tool)
                    });
                    Ok::<_, u8>(())
                }),
            )?;
            run(At(55), &mut cmd)
        }

        // verus-boundary 3c77caba8055692aec1a40bc86e7dd6ed3c93f72f5925f1777e81916aed177e0 Supply OS path lookup and link actions to locate_tool, bind_link and link_result in verified order.
        fn bind(&self) -> Result<()> {
            crate::construction::execute_ordered(
                self.programs.len(),
                &mut crate::construction::NativeSteps(|i: usize| {
                    let path = Path::new(&self.programs[i]);
                    let name = path.file_name().expect("validated registered basename");
                    let result = super::bind_link(
                        || {
                            super::locate_tool(
                                name.as_bytes(),
                                || self.stage.join("mise").into_os_string(),
                                || required(At(58), self.manager(&["which"]).arg(name)),
                            )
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
                    );
                    super::link_result(result, || {
                        message(
                            1,
                            format_args!("File occupies registered tool: {}", path.display()),
                        )
                    })
                }),
            )
        }

        // verus-boundary 8420ca330411d655d304d0e1b47ced4972fd383d334c4dd318a4dad1189cfc42 Supply native processes and filesystem actions to perform_step and platform_setting.
        fn perform(&mut self, step: Setup) -> Result<()> {
            let mise = self.stage.join("mise");
            super::perform_step(
                self,
                step,
                |host| {
                    let mut directory = host.runner_temp()?;
                    directory.push("/chrono-mise");
                    host.stage = directory.into();
                    run(
                        At(8),
                        command("mkdir", &["-p", "-m", "700"]).arg(&host.stage),
                    )
                },
                |host| {
                    let mut template = host.runner_temp()?;
                    template.push("/chrono-mise.XXXXXXXX");
                    host.stage =
                        required(At(5), Command::new("mktemp").arg("-d").arg(template))?.into();
                    Ok(())
                },
                |host| {
                    let (system, _) = capture(host.site(9, 6), &mut command("uname", &["-s"]));
                    let (arch, _) = capture(host.site(9, 6), &mut command("uname", &["-m"]));
                    host.asset = ci_mise_asset(&format!(
                        "{}/{}",
                        system.to_string_lossy(),
                        arch.to_string_lossy()
                    ))
                    .ok_or_else(|| message(1, "Unsupported hosted platform"))?;
                    let setting =
                        super::platform_setting(host.asset, host.installer.is_some(), |key| {
                            required(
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
                            )
                        })?;
                    if let Some(config) = setting {
                        host.config = config;
                    }
                    Ok(())
                },
                |host| host.packages(),
                |host| {
                    let url = format!(
                        "https://github.com/jdx/mise/releases/download/v2026.11.12/mise-v2026.11.12-{}",
                        host.asset
                    );
                    run(
                        host.site(34, 11),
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
                        .arg(&mise),
                    )
                },
                |host| {
                    let digest = ci_mise_digest(host.asset).expect("supported manager asset");
                    let mut cmd = command("shasum", &["-a", "256", "-c", "-"]);
                    cmd.current_dir(&host.stage).stdin(Stdio::piped());
                    let mut child = cmd
                        .spawn()
                        .map_err(|e| host.site(35, 12).spawn_error(&cmd, e))?;
                    // As in the pipeline, the checksum reader determines the exit status.
                    let _ = writeln!(
                        child.stdin.take().expect("piped checksum input"),
                        "{digest}  mise"
                    );
                    success(code(child.wait().map_err(|e| message(1, e))?))
                },
                |host| run(host.site(36, 13), command("chmod", &["700"]).arg(&mise)),
                |host| {
                    let path =
                        env::var_os("PATH").ok_or_else(|| host.site(37, 14).variable("PATH"))?;
                    host.search_path = host.stage.as_os_str().to_owned();
                    host.search_path.push(":");
                    host.search_path.push(path);
                    run(host.site(38, 15), &mut host.manager(&["trust"]))
                },
                |host| {
                    let script = host.installer.as_deref().expect("declared host installer");
                    run(
                        At(16),
                        Command::new("sh")
                            .arg(script)
                            .env("PATH", &host.search_path),
                    )
                },
                |host| host.select(),
                |host| host.install(),
                |host| host.bind(),
                |host| {
                    let mut file = append_paths(host.site(66, 17))?;
                    file.write_all(host.stage.as_os_str().as_bytes())
                        .and_then(|_| file.write_all(b"\n"))
                        .map_err(|e| message(1, e))
                },
                |host| {
                    run(
                        host.site(67, 18),
                        host.manager(&["bin-paths"])
                            .stdout(append_paths(host.site(67, 18))?),
                    )
                },
            )
        }
    }

    impl Operations<Setup> for Hosted {
        // verus-boundary 1ba5eac19f410b816ecc33957a40019b7750dd3d350e2562bc509575100d3a29 Supply one native setup effect status via step_status to the verified execute trace.
        fn apply(&mut self, step: Setup) -> u8 {
            super::step_status(self.perform(step))
        }
    }

    // verus-boundary 86b576b1e15ba95dcffdf80b97be73b09e2d5f46ffc75e8d37c79a3cc9d9c540 Initialize the native package path for execute with setup_steps.
    pub fn bootstrap(package_request: &Path, rustup_archive_cache: Option<&Path>) -> u8 {
        let mut setup = Hosted {
            package_request: package_request.to_owned(),
            rustup_archive_cache: rustup_archive_cache.map(Path::to_owned),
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
        // verus-boundary 1e833708cfe73548a63be3bf1877d13592d4109ea41f4cf42ab6156b45bc3db3 Read the link target and execute check_step commands with check_output redirection.
        fn apply(&mut self, index: usize) -> u8 {
            super::check_step(
                index,
                || {
                    let (target, _) = capture(CheckAt(3), Command::new("readlink").arg(&self.link));
                    super::link_status(target.as_bytes(), self.target.as_os_str().as_bytes())
                },
                |position| {
                    let check = &self.commands[position];
                    let mut cmd = Command::new(&check.program);
                    cmd.args(&check.args);
                    let cmd = super::check_output(&mut cmd, check.discard_stdout, |cmd| {
                        cmd.stdout(Stdio::null())
                    });
                    super::step_status(run(CheckAt(index + 3), cmd))
                },
            )
        }
    }

    // verus-boundary 23b553f171c2646fc86a7d845bad85d8b5fb1e049554a6241b65e5d247d7fa40 Decode the native installation request for check_request and execute the check_steps indices.
    pub fn check(request: &Path) -> u8 {
        super::check_request(read(request), |mut installation: Installation| {
            let indices = super::check_steps(installation.commands.len());
            execute(&indices, &mut installation)
        })
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{bootstrap, check, delegate};
