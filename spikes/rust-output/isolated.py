"""Keep libtest outside the workspace that contains the actual program."""
from panic import *

def trial():
    d=WORK/"isolated"
    if d.exists(): shutil.rmtree(d)
    package(d/"program","program",ABORT, GUARD+'''
fn main() {
    assert!(cfg!(panic = "abort"));
    if std::env::args().nth(1).as_deref() == Some("panic") {
        let _ = std::thread::spawn(|| panic!("background")).join();
    }
}
''',"main")
    package(d/"runner","runner","",'''
#[cfg(test)]
mod tests {
    fn child(name: &str) -> std::process::ExitStatus {
        std::process::Command::new(std::env::var_os("QCARGO").unwrap())
            .args(["run", "-q", "--offline", "--manifest-path", "../program/Cargo.toml", "--", name])
            .status().unwrap()
    }
    #[test]
    fn healthy() { assert!(child("ok").success()); }
    #[test]
    fn background() { assert!(child("panic").success()); }
}
''')
    cargo(d/"runner",CHECK,0,QCARGO=Q)
    cargo(d/"runner","test healthy",0,QCARGO=Q)
    assert "background" in cargo(d/"runner","test background",101,QCARGO=Q)
    cargo(d/"program","build",101,CARGO_PROFILE_DEV_PANIC="unwind")

if __name__=="__main__": trial()
