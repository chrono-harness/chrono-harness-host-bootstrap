//! A runner session holds the actual host leases while bootstrap builds or reads originals.
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    collections::BTreeMap,
    io::{BufRead, BufReader, Write},
    net::Shutdown,
    os::fd::{AsFd, OwnedFd},
    os::unix::net::UnixStream,
    path::{Path, PathBuf},
    process::{Child, ChildStdout, Command, Stdio},
    rc::{Rc, Weak},
};
#[cfg(not(verus_keep_ghost))]
type Client = Rc<RefCell<Session>>;
#[cfg(not(verus_keep_ghost))]
::std::thread_local! {static SESSIONS: RefCell<BTreeMap<PathBuf,Weak<RefCell<Session>>>> = RefCell::new(BTreeMap::new());}
#[cfg(not(verus_keep_ghost))]
struct Session {
    socket: UnixStream,
    output: BufReader<ChildStdout>,
    child: Child,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Session {
    // verus-boundary 110835885299595557373fe37f33580c02f1957e4c80ec9c5494e3e88b10ee8d Shut down the Unix request channel and wait for the session child.
    fn drop(&mut self) {
        let _ = self.socket.shutdown(Shutdown::Write);
        let _ = self.child.wait();
    }
}
#[cfg(not(verus_keep_ghost))]
impl Session {
    // verus-boundary 3b04fb74561e4547f4d88adf5c7d2c8bd425562cf6f9f4894d168017269369af Supply native weak reference counts to live_session and create a retained-artifacts child only through session.
    fn open(root: &Path) -> Result<Client, String> {
        SESSIONS.with(|sessions| {
            let mut sessions = sessions.borrow_mut();
            session(sessions.get(root).and_then(Weak::upgrade), || {
                let (socket, input) = UnixStream::pair().map_err(|e| e.to_string())?;
                let mut child = Command::new("chrono-harness")
                    .arg("retained-artifacts-v1")
                    .current_dir(root)
                    .stdin(Stdio::from(OwnedFd::from(input)))
                    .stdout(Stdio::piped())
                    .spawn()
                    .map_err(|e| format!("retained-artifacts-v1: {e}"))?;
                let output = BufReader::new(child.stdout.take().expect("piped session response"));
                let session = Rc::new(RefCell::new(Session {
                    socket,
                    output,
                    child,
                }));
                sessions.retain(|_, weak| live_session(weak.strong_count()));
                sessions.insert(root.to_owned(), Rc::downgrade(&session));
                Ok(session)
            })
        })
    }
    // verus-boundary 4b90102b84d6380c463fac314892b8d8a75bac4dea71d0b084498f808fa8dc85 Encode JSON and exchange a line over the native socket for send_request and reply.
    fn call<T: serde::de::DeserializeOwned>(&mut self, op: Value) -> Result<T, String> {
        send_request(
            serde_json::to_writer(&mut self.socket, &op).map_err(|e| e.to_string()),
            || self.socket.write_all(b"\n").map_err(|e| e.to_string()),
        )?;
        let mut line = Vec::new();
        self.output
            .read_until(b'\n', &mut line)
            .map_err(|e| e.to_string())?;
        reply(
            &line,
            || match self.child.wait() {
                Ok(status) => format!("retained-artifacts-v1 ended without a response: {status}"),
                Err(error) => error.to_string(),
            },
            |bytes| {
                serde_json::from_slice::<Result<T, String>>(bytes).map_err(|e| e.to_string())?
            },
        )
    }
    // verus-boundary c58410c0f3157741120b315f8f2921d02d6dc21dd7c25254e6edd7b5818c78ff Serialize the publication envelope for the retained-artifacts runner.
    fn publication<T: serde::de::DeserializeOwned>(&mut self, action: Value) -> Result<T, String> {
        self.call(json!({"operation":"publication","action":action}))
    }
    // verus-boundary aa2f23411cd571bb7a0a8d2f02d9050b63c36ac794bbbd92f84a85519100e2c8 Supply recvmsg flags and marker to receive_rights before extracting native SCM_RIGHTS for descriptor_batch and descriptor_pages.
    fn append_descriptors(&mut self, result: &mut Vec<OwnedFd>) -> Result<(), String> {
        use rustix::net::{
            RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, recvmsg,
        };
        use std::{io::IoSliceMut, mem::MaybeUninit};
        let state = RefCell::new((self, result));
        descriptor_pages(|offset| {
            let mut current = state.borrow_mut();
            let (session, result) = &mut *current;
            let n = session.call(json!({"operation":"scoped-descriptors","offset":offset}))?;
            descriptor_batch(n, || {
                let mut marker = [0u8];
                let mut buffer = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(BATCH))];
                let mut controls = RecvAncillaryBuffer::new(&mut buffer);
                #[cfg(target_os = "linux")]
                let flags = RecvFlags::CMSG_CLOEXEC;
                #[cfg(not(target_os = "linux"))]
                let flags = RecvFlags::empty();
                let msg = recvmsg(
                    &session.socket,
                    &mut [IoSliceMut::new(&mut marker)],
                    &mut controls,
                    flags,
                )
                .map_err(|e| e.to_string())?;
                receive_rights(
                    msg.bytes,
                    marker[0],
                    msg.flags.contains(ReturnFlags::CTRUNC),
                    || {
                        let before = result.len();
                        for control in controls.drain() {
                            if let RecvAncillaryMessage::ScmRights(fds) = control {
                                for fd in fds {
                                    rustix::io::fcntl_setfd(
                                        fd.as_fd(),
                                        rustix::io::FdFlags::CLOEXEC,
                                    )
                                    .map_err(|e| e.to_string())?;
                                    result.push(fd);
                                }
                            }
                        }
                        Ok(result.len() - before)
                    },
                )
            })
        })
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e9e4927a14a74dc7ad758e834574ddb47ee6f7ce7f95a0df62cc9175919427ce Visit weak OS sessions and collect OwnedFd values via descriptor_step and descriptor_result.
pub(crate) fn active_descriptors() -> Result<Vec<OwnedFd>, String> {
    SESSIONS.with(|sessions| {
        let sessions = sessions.borrow();
        let clients = sessions.values().filter_map(Weak::upgrade);
        descriptor_result(crate::files::visit_until(
            (clients, Vec::new()),
            sessions.len(),
            |(mut remaining, fds)| {
                let next = remaining.next();
                descriptor_step(remaining, next, fds, |client, mut fds| {
                    client.borrow_mut().append_descriptors(&mut fds)?;
                    Ok(fds)
                })
            },
        ))
    })
}
#[cfg(not(verus_keep_ghost))]
pub struct Scope {
    client: Client,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e89f760e08ee09426a9a13df48c0bfa2ecab66e388d2ab1749c0137dc8daf865 Attach the root's live process session to the native scope.
pub fn scope(root: &Path) -> Result<Scope, String> {
    Ok(Scope {
        client: Session::open(root)?,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 549aeee264105c9d08785749702602e16aa324c972162e5053d951a44ccf8da5 Convert a host-relative Unix path to a UTF-8 request field.
fn relative<'a>(root: &Path, path: &'a Path) -> Result<&'a str, String> {
    path.strip_prefix(root)
        .ok()
        .and_then(Path::to_str)
        .ok_or_else(|| format!("invalid host-relative path: {}", path.display()))
}
#[cfg(not(verus_keep_ghost))]
pub struct Publication {
    scope: Scope,
    path: String,
    open: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Publication {
    // verus-boundary 61739b02396091f0292fe21b917085266a010e7615282ff1f41ade4a947f9f83 Supply the native close request to close_publication before dropping the Rust guard.
    fn drop(&mut self) {
        let _ = close_publication(&mut self.open, || {
            self.scope
                .client
                .borrow_mut()
                .publication(json!({"kind":"close","path":self.path}))
        });
    }
}
#[cfg(not(verus_keep_ghost))]
impl Scope {
    // verus-boundary eabd47713d7f0b85fe8e376a2081236d22d7f2eca3ae9bca3711ba7991c9ee68 Decode the runner's directory and adoption reply and construct its native handle via acquired.
    pub fn create(
        &self,
        root: &Path,
        parent: &Path,
        prefix: &str,
        producer: &str,
        outcome: Value,
    ) -> Result<(PathBuf, Option<Publication>), String> {
        #[derive(serde::Deserialize)]
        struct Created {
            path: String,
            adopted: bool,
        }
        let created:Created=self.client.borrow_mut().publication(json!({"kind":"create","parent":relative(root,parent)?,"prefix":prefix,"producer":producer,"outcome":outcome}))?;
        let directory = root.join(&created.path);
        Ok((
            directory,
            acquired(created.adopted, || Publication {
                scope: Scope {
                    client: self.client.clone(),
                },
                path: created.path,
                open: true,
            }),
        ))
    }
    // verus-boundary 863cf7f8e677b589ed4e7cf3ca16febb9e338ac130608c1be9f58750f7742e1d Send the retain-diagnostic publication request with its relative path.
    pub fn diagnostic(&self, path: &str) -> Result<(), String> {
        self.client
            .borrow_mut()
            .publication(json!({"kind":"retain-diagnostic","path":path}))
    }
    // verus-boundary 3a206fd83609bd005522176b578f79d3789166df2cc1527a50f68d7ab43400e1 Encode the original dependency paths for the runner.
    pub fn dependencies(&self, path: &str, originals: &[String]) -> Result<(), String> {
        self.client
            .borrow_mut()
            .call(json!({"operation":"dependencies","path":path,"originals":originals}))
    }
    // verus-boundary db0664f5522d5c23c7f09108de9aec8c47eb01a2d6f9740f97c7eea653ca1200 Publish the JSON slot, path and input references to the runner.
    pub fn reference(&self, slot: &str, path: &str, inputs: &[String]) -> Result<(), String> {
        self.client
            .borrow_mut()
            .publication(json!({"kind":"reference","slot":slot,"path":path,"inputs":inputs}))
    }
    // verus-boundary a0aed8bdf2225d8a5add4f14ec10254728c4c841f6854b2d3cee769f48b65eb5 Send the slot settlement request to the runner.
    pub fn settle(&self, slot: &str, path: &str) -> Result<(), String> {
        self.client
            .borrow_mut()
            .publication(json!({"kind":"settle","slot":slot,"path":path}))
    }
    // verus-boundary 82789fa68ac08be94ec870aa807f8f767190db5b77aed83276966b40a92ea922 Dispatch native retention calls for read_lease and wrap the returned token via retained_handle.
    pub fn read(&self, path: &str, slot: Option<&str>) -> Result<Option<Read>, String> {
        let token: Option<u64> = read_lease(
            slot,
            |slot| {
                self.client
                    .borrow_mut()
                    .publication(json!({"kind":"read-selected","path":path,"slot":slot}))
            },
            || {
                self.client
                    .borrow_mut()
                    .call(json!({"operation":"retain-read","path":path}))
            },
        )?;
        Ok(retained_handle(token, |token| Read {
            client: self.client.clone(),
            token,
        }))
    }
}
#[cfg(not(verus_keep_ghost))]
pub struct Read {
    client: Client,
    token: u64,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Read {
    // verus-boundary 17d36f458953f6ccff8538bc05442ad7be6dcf2d3fd22ab0c02f4cbe1f7affcd Send the release-read request with the runner's lease token.
    fn drop(&mut self) {
        let _: Result<(), _> = self
            .client
            .borrow_mut()
            .publication(json!({"kind":"release-read","token":self.token}));
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 271cd2fc325c8d8a2cf0cbb1882481ccf7dde84930cb3d1d75f2a7cdb0b86dcc Encode a producer enrollment and attach the native session using acquired.
pub fn enroll(
    root: &Path,
    producer: &str,
    directory: &Path,
    outcome: Value,
) -> Result<Option<Publication>, String> {
    let scope = scope(root)?;
    let path = relative(root, directory)?.to_owned();
    let adopted: bool = scope
        .client
        .borrow_mut()
        .publication(json!({"kind":"enroll","path":path,"producer":producer,"outcome":outcome}))?;
    Ok(acquired(adopted, || Publication {
        scope,
        path,
        open: true,
    }))
}
#[cfg(not(verus_keep_ghost))]
impl Publication {
    // verus-boundary 77aedfd26042f829c68345238f861cb0f7b83d827e3f8e09865dc6e12328ec0b Pass the OS parent suffix and UTF-8 filename observations to filename.
    fn name<'a>(&self, path: &'a Path) -> Result<&'a str, String> {
        filename(
            path.parent().map(|p| p.ends_with(&self.path)),
            path.file_name().and_then(|s| s.to_str()),
        )
        .map_err(String::from)
    }
    // verus-boundary 28d54bde409ce30793da96e581872a5290ba429749272fbb784ecefddd5a2bab Supply the runner reservation, exclusive open, write_all and sync_all to reserved_write.
    pub fn write_file(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        let destination:PathBuf=self.scope.client.borrow_mut().publication(json!({"kind":"reserve-write","path":self.path,"name":self.name(path)?,"length":bytes.len()}))?;
        reserved_write(
            destination == path,
            bytes,
            || {
                std::fs::OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .open(destination)
                    .map_err(|e| e.to_string())
            },
            |mut file, data| {
                file.write_all(data).map_err(|e| e.to_string())?;
                Ok(file)
            },
            |file| file.sync_all().map_err(|e| e.to_string()),
        )
    }
    // verus-boundary c408380f5a30c7ebbdddef95d5466410b37edf909066233b868a68ff405cc9c4 Encode the native source and checked target name for a runner copy.
    pub fn copy_file(&self, source: &Path, target: &Path) -> Result<(), String> {
        self.scope.client.borrow_mut().publication(
            json!({"kind":"copy","path":self.path,"source":source,"name":self.name(target)?}),
        )
    }
    // verus-boundary f35539658b695085735afa59298d4733f154565b0667be72bae760e2f7995643 Serialize a consumer declaration for the native publication session.
    pub fn accept_consumer(&self, consumer: &Value) -> Result<(), String> {
        self.scope
            .client
            .borrow_mut()
            .publication(json!({"kind":"accept-consumer","path":self.path,"consumer":consumer}))
    }
    // verus-boundary 5adb21460e037d1f534f5391eaf48e9f87188a3fd45a2a4fbd95bcbf255c855b Request protection for the consumer and decode the runner reply.
    pub fn protect_consumer(&self, consumer: &str) -> Result<Value, String> {
        self.scope
            .client
            .borrow_mut()
            .publication(json!({"kind":"protect-consumer","path":self.path,"consumer":consumer}))
    }
    // verus-boundary c2d7f910196fa1462bb51f94991497d54c922ff5a6e26f9f728c37ce6b475cd8 Send the JSON outcome under complete_once before dropping the publication.
    pub fn complete(mut self, outcome: Value) -> Result<(), String> {
        complete_once(&mut self.open, || {
            self.scope
                .client
                .borrow_mut()
                .publication(json!({"kind":"complete","path":self.path,"outcome":outcome}))
        })
    }
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::files::Visit;
#[cfg(not(verus_keep_ghost))]
use crate::files::Visit;

verus! {
pub const BATCH: usize = 32;

fn descriptor_step<S,C,T,E,F:FnOnce(C,T)->Result<T,E>>(remaining:S, next:Option<C>, fds:T, append:F)
    -> (out:Visit<(S,T),Result<T,E>>)
    requires forall|c:C| append.requires((c,fds)),
    ensures match next {
        None => out == Visit::Stop(Ok(fds)),
        Some(c) => match out {
            Visit::Next((rest,all)) => rest == remaining && append.ensures((c,fds),Ok::<T,E>(all)),
            Visit::Stop(Err(error)) => append.ensures((c,fds),Err::<T,E>(error)),
            _ => false,
        },
    },
{
    let Some(client) = next else { return Visit::Stop(Ok(fds)); };
    match append(client,fds) {
        Ok(all) => Visit::Next((remaining,all)),
        Err(e) => Visit::Stop(Err(e)),
    }
}

fn descriptor_result<S,T,E>(visited:Visit<(S,T),Result<T,E>>) -> (out:Result<T,E>)
    ensures out == match visited {
        Visit::Next((_,fds)) => Ok(fds),
        Visit::Stop(result) => result,
    },
{
    match visited {
        Visit::Next((_,fds)) => Ok(fds),
        Visit::Stop(result) => result,
    }
}

pub fn live_session(strong:usize) -> (keep:bool)
    ensures keep == (strong > 0),
{ strong > 0 }

pub fn send_request<E,N:FnOnce()->Result<(),E>>(encoded:Result<(),E>, newline:N) -> (out:Result<(),E>)
    requires newline.requires(()),
    ensures match encoded { Err(e) => out == Err(e), Ok(()) => newline.ensures((),out) },
{
    encoded?;
    newline()
}

pub fn receive_rights<F:FnOnce()->Result<usize,String>>(bytes:usize, marker:u8, truncated:bool,
    receive:F) -> (out:Result<usize,String>)
    requires receive.requires(()),
    ensures if bytes == 1 && marker == 1 && !truncated { receive.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "invalid retained descriptor transfer"@ },
{
    if !transfer(bytes,marker,truncated) {
        return Err("invalid retained descriptor transfer".to_string());
    }
    receive()
}

pub fn close_publication<E,F:FnOnce()->Result<(),E>>(open:&mut bool, close:F)
    -> (out:Result<(),E>)
    requires close.requires(()),
    ensures !*final(open), if *old(open) { close.ensures((),out) } else { out == Ok(()) },
{
    if take_close(open) { close() } else { Ok(()) }
}

pub fn retained_handle<T,H,F:FnOnce(T)->H>(token:Option<T>, create:F) -> (out:Option<H>)
    requires forall|t:T| create.requires((t,)),
    ensures match token {
        Some(t) => out.is_some() && create.ensures((t,),out.unwrap()),
        None => out.is_none(),
    },
{
    match token { Some(t) => Some(create(t)), None => None }
}

pub fn transfer(bytes: usize, marker: u8, truncated: bool) -> (ok: bool)
    ensures ok == (bytes == 1 && marker == 1 && !truncated),
{ bytes == 1 && marker == 1 && !truncated }

pub fn descriptor_batch<R: FnOnce() -> Result<usize,String>>(declared: usize, receive: R)
    -> (out: Result<bool,String>)
    requires receive.requires(()),
    ensures if declared == 0 { out == Ok(false) }
        else if declared > BATCH { out.is_err() && out->Err_0@ == "invalid retained descriptor count"@ }
        else {
            (out.is_err() && receive.ensures((),Err::<usize,String>(out->Err_0)))
            || exists|actual:usize| #[trigger] receive.ensures((),Ok::<usize,String>(actual))
                && if actual == declared { out == Ok(declared == BATCH) }
                    else { out.is_err() && out->Err_0@ == "incomplete retained descriptor transfer"@ }
        },
{
    if declared == 0 { return Ok(false); }
    if declared > BATCH { return Err("invalid retained descriptor count".to_string()); }
    if receive()? != declared { return Err("incomplete retained descriptor transfer".to_string()); }
    Ok(declared == BATCH)
}

/// Every preceding request completed a full batch. Only a short batch terminates successfully.
#[verifier::prophetic]
pub open spec fn full_pages<F: Fn(usize) -> Result<bool,String>>(page: F, count: int) -> bool {
    forall|i:int| 0 <= i < count ==>
        #[trigger] page.ensures((((i * BATCH) as usize),),Ok::<bool,String>(true))
}

pub fn descriptor_pages<F: Fn(usize) -> Result<bool,String>>(page: F)
    -> (out: Result<(),String>)
    requires forall|offset:usize| page.requires((offset,)),
    ensures exists|i:usize| #[trigger] full_pages(page,i as int)
        && i * BATCH <= usize::MAX && ({
            let offset = (i * BATCH) as usize;
            match out {
                Ok(()) => page.ensures((offset,),Ok::<bool,String>(false)),
                Err(e) => page.ensures((offset,),Err::<bool,String>(e)) ||
                    (page.ensures((offset,),Ok::<bool,String>(true)) && offset + BATCH > usize::MAX
                        && e@ == "retained descriptor offset overflow"@),
            }
        }),
{
    let mut i = 0usize;
    loop
        invariant i * BATCH <= usize::MAX, full_pages(page,i as int),
            forall|offset:usize| page.requires((offset,)),
        decreases usize::MAX - i,
    {
        let offset = i * BATCH;
        if !page(offset)? { return Ok(()); }
        if offset > usize::MAX - BATCH { return Err("retained descriptor offset overflow".to_string()); }
        assert(full_pages(page,i+1));
        i += 1;
    }
}

/// An expired session must be opened again; a live one owns its original leases.
pub fn session<T,E,F: FnOnce() -> Result<T,E>>(live: Option<T>, open: F) -> (out: Result<T,E>)
    requires open.requires(()),
    ensures match live { Some(client) => out == Ok(client), None => open.ensures((),out) },
{
    match live { Some(client) => Ok(client), None => open() }
}

/// A partial line is never a response, even when its bytes are valid JSON.
pub fn reply<T,W,D>(line: &[u8], wait: W, decode: D) -> (out: Result<T,String>)
    where W: FnOnce() -> String, D: FnOnce(&[u8]) -> Result<T,String>,
    requires wait.requires(()), decode.requires((line,)),
    ensures if line.len() == 0 { out.is_err() && wait.ensures((),out->Err_0) }
        else if line@[line.len()-1] != 10 {
            out.is_err() && out->Err_0@ == "retained-artifacts-v1 returned an incomplete response"@
        } else { decode.ensures((line,),out) },
{
    if line.len() == 0 { return Err(wait()); }
    if !complete_reply(line) {
        return Err("retained-artifacts-v1 returned an incomplete response".to_string());
    }
    decode(line)
}

pub fn read_lease<T,E,S,R>(slot: Option<&str>, selected: S, retain: R) -> (out: Result<Option<T>,E>)
    where S: FnOnce(&str) -> Result<Option<T>,E>, R: FnOnce() -> Result<(),E>,
    requires forall|s:&str| selected.requires((s,)), retain.requires(()),
    ensures match slot {
        Some(s) => selected.ensures((s,),out),
        None => match out {
            Ok(token) => token == None && retain.ensures((),Ok::<(),E>(())),
            Err(e) => retain.ensures((),Err::<(),E>(e)),
        },
    },
{
    match slot {
        Some(s) => selected(s),
        None => { retain()?; Ok(None) }
    }
}

fn take_close(open: &mut bool) -> (close: bool)
    ensures close == *old(open), !*final(open),
{
    let active = *open;
    *open = false;
    active
}

pub fn acquired<T,F: FnOnce() -> T>(adopted: bool, create: F) -> (out: Option<T>)
    requires create.requires(()),
    ensures out.is_some() == adopted, adopted ==> create.ensures((),out.unwrap()),
{
    if adopted { Some(create()) } else { None }
}

/// Disarm automatic close before sending completion, including when its reply is lost.
pub fn complete_once<E,F: FnOnce() -> Result<(),E>>(open: &mut bool, complete: F) -> (out: Result<(),E>)
    requires complete.requires(()),
    ensures !*final(open), complete.ensures((),out),
{
    *open = false;
    complete()
}

pub fn filename(parent: Option<bool>, name: Option<&str>) -> (out: Result<&str,&'static str>)
    ensures match parent {
        None => out == Err("missing publication parent"),
        Some(false) => out == Err("output does not belong to publication"),
        Some(true) => match name {
            None => out == Err("invalid publication filename"),
            Some(file) => out == Ok(file),
        },
    },
{
    match parent {
        None => Err("missing publication parent"),
        Some(false) => Err("output does not belong to publication"),
        Some(true) => match name { Some(file) => Ok(file), None => Err("invalid publication filename") },
    }
}

pub fn reserved_write<T,O,W,S>(same: bool, bytes: &[u8], open: O, write: W, sync: S)
    -> (out: Result<(),String>)
    where O: FnOnce() -> Result<T,String>, W: FnOnce(T,&[u8]) -> Result<T,String>,
          S: FnOnce(T) -> Result<(),String>,
    requires open.requires(()), forall|f:T| write.requires((f,bytes)), forall|f:T| sync.requires((f,)),
    ensures if !same { out.is_err() && out->Err_0@ == "retained write destination changed"@ }
        else {
            (out.is_err() && open.ensures((),Err::<T,String>(out->Err_0)))
            || exists|file:T| #[trigger] open.ensures((),Ok::<T,String>(file)) && (
                (out.is_err() && write.ensures((file,bytes),Err::<T,String>(out->Err_0)))
                || exists|written:T| #[trigger] write.ensures((file,bytes),Ok::<T,String>(written))
                    && sync.ensures((written,),out)
            )
        },
{
    if !same { return Err("retained write destination changed".to_string()); }
    let file = open()?;
    let written = write(file,bytes)?;
    sync(written)
}

pub fn complete_reply(line: &[u8]) -> (complete: bool)
    ensures complete == (line@.len() > 0 && line@[line@.len() - 1] == 10u8),
{
    line.len() > 0 && line[line.len()-1] == 10
}
}
