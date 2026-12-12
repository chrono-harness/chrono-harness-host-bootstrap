use std::{env,fs,os::unix::fs::{PermissionsExt,symlink},path::{Path,PathBuf},process::Command,os::unix::process::ExitStatusExt};
#[derive(Debug,PartialEq)]
struct Seen {status:(Option<i32>,Option<i32>),out:Vec<u8>,err:Vec<u8>,calls:Vec<u8>,build:Option<Vec<u8>>}
fn observe(root:&Path,source:&Path,case:usize)->Seen {
    let scratch=root.join("scratch");let build=scratch.join("build.jsonl");let calls=root.join("calls");
    fs::create_dir_all(&scratch).unwrap();
    if build.is_dir(){fs::remove_dir(&build).unwrap()}else if build.is_file(){fs::remove_file(&build).unwrap()}
    if calls.exists(){fs::remove_file(&calls).unwrap()}
    let ci=root.join(".chrono-harness/ci/install.sh");let tool=root.join(".chrono-harness/bin/chrono-harness");
    for p in [&ci,&tool]{if p.symlink_metadata().is_ok(){fs::remove_file(p).unwrap()}}
    if case!=4{fs::write(&ci, b"").unwrap()}
    if case!=5{symlink(root.join("mock"),&tool).unwrap()}
    fs::copy(source,root.join("check.sh")).unwrap();
    fs::set_permissions(root.join("check.sh"),fs::Permissions::from_mode(0o755)).unwrap();
    for tool_name in ["chrono-host-bootstrap","cargo"]{let p=root.join("bin").join(tool_name);if p.symlink_metadata().is_ok(){fs::remove_file(&p).unwrap()}if !((case==19||case==21)&&tool_name=="chrono-host-bootstrap" || case==20&&tool_name=="cargo"){symlink(root.join("mock"),p).unwrap()}}
    if case==22 {fs::remove_file(&tool).unwrap();fs::write(&tool,b"no execute").unwrap();}
    let mut cmd=Command::new("./check.sh");
    cmd.current_dir(root).env_clear().env("PATH",root.join("bin")).env("COMPONENT_CHECK_CALLS",&calls);
    match case {
       0=>{cmd.arg("--bad");},1=>{cmd.args(["--native","extra"]);},2..=5|22=>{if case==3{cmd.env("CHRONO_CHECK_SOURCE","adhoc");}},
       6|19=>{cmd.arg("--native");}, _=>{
           cmd.arg("--native-in-directory");
           if case!=7{cmd.env("CHRONO_NATIVE_SCRATCH",&scratch);}
           if case==8{cmd.env("CHRONO_NATIVE_SCRATCH","");}
           if case==9{cmd.env("CARGO_TARGET_DIR","relative override");}
           if (11..=16).contains(&case){cmd.env("COMPONENT_CHECK_STOP",(case-10).to_string());}
           if case==17{fs::create_dir(&build).unwrap();}
           if case==18{fs::remove_dir(&scratch).unwrap();}
       }
    }
    let res=cmd.output().unwrap();Seen{status:(res.status.code(),res.status.signal()),out:res.stdout,err:res.stderr,calls:fs::read(&calls).unwrap_or_default(),build:fs::read(&build).ok()}
}
fn main(){
 let a:Vec<_>=env::args_os().skip(1).map(PathBuf::from).collect();
 assert_eq!(a.len(),6);let [original,candidate,owner,fixture,recipe,root]=a.as_slice() else{unreachable!()};
 assert!(!root.exists());fs::create_dir_all(root).unwrap();let root=root.canonicalize().unwrap();
 fs::create_dir_all(root.join(".chrono-harness/ci/seeds")).unwrap();
 fs::create_dir_all(root.join(".chrono-harness/bin")).unwrap();fs::create_dir(root.join("bin")).unwrap();
 fs::copy(recipe,root.join(".chrono-harness/ci/native-check.json")).unwrap();
 let asset=if cfg!(target_os="macos"){"chrono-host-bootstrap-macos-aarch64"}else{"chrono-host-bootstrap-linux-x86_64"};
 symlink(owner.canonicalize().unwrap(),root.join(".chrono-harness/ci/seeds").join(asset)).unwrap();
 symlink(fixture.canonicalize().unwrap(),root.join("mock")).unwrap();
 for k in ["cargo","chrono-host-bootstrap"]{symlink(root.join("mock"),root.join("bin").join(k)).unwrap();}
 for (n,t) in [("bash","/bin/bash"),("dirname","/usr/bin/dirname")]{symlink(t,root.join("bin").join(n)).unwrap();}
 let mut failed=0;for case in 0..=22 {let expected=observe(&root,original,case);let got=observe(&root,candidate,case);if got!=expected{
   failed+=1;eprintln!("case {case}\nold status={:?} stderr={}\nnew status={:?} stderr={}\nstdout match {} calls match {} build match {}", expected.status,String::from_utf8_lossy(&expected.err),got.status,String::from_utf8_lossy(&got.err),expected.out==got.out,expected.calls==got.calls,expected.build==got.build);
 }else{println!("case {case} stdout/stderr, exit, calls and build match");}}
 assert_eq!(failed,0);
}
