"""Run each hook experiment as its own test process. No shared hook state."""
from trials import HERE, Q, WORK, run, write
import shutil

ROOT = WORK/"hooks"
for strict in [False, True]:
    d = ROOT/("strict" if strict else "file")
    if d.exists(): shutil.rmtree(d)
    shutil.copytree(HERE/"hook", d)
    file = d/"src/lib.rs"
    if strict:
        s=file.read_text()
        i,j=s.index("        static ONCE:"),s.index("    #[test]")
        write(file,s[:i]+'''        static INSTALL: std::sync::Once = std::sync::Once::new();
        INSTALL.call_once(|| std::panic::set_hook(Box::new(|info| {
            eprintln!("STOPPED {info}");
            std::process::abort();
        })));
    }
'''+s[j:])
    write(d/"tests/consumer.rs",'''#[test]
fn foreign_test() {
    let mut x=1;
    let caught=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||hook::work(&mut x,true)));
    println!("caught={} x={x}",caught.is_err());
    assert!(caught.is_err() && x==0);
}
''')
    for release in [False, True]:
        def case(name,expected,marker=""):
            target=["--test","consumer"] if name=="foreign_test" else ["--lib"]
            result=run(Q,"test","--offline",*(["--release"] if release else []), *target,
                       "--",name,"--include-ignored","--exact","--nocapture",
                       cwd=d,env={"RUSTFLAGS":"-Dwarnings"},ok=False)
            s=result.stdout
            if "STOPPED" in s and ("SIGABRT" in s or "signal: 6" in s): outcome="abort"
            elif "1 passed" in s and result.returncode==0: outcome="pass"
            elif "1 failed" in s and result.returncode==101: outcome="fail"
            else: raise AssertionError(s[-1400:])
            print(d.name,"release" if release else "dev",name,outcome,marker,flush=True)
            assert outcome==expected and marker in s,s[-1600:]
        case("tests::good","pass")
        case("tests::own_assert","abort" if strict else "fail")
        for name in ("from_crate","on_thread","caught"): case("tests::"+name,"abort")
        case("tests::resumed","pass")
        for name in ("same_file","tracked"):
            if strict: case("extra::"+name,"abort")
            else: case("extra::"+name,"pass","caught=true x=0")
        for name in ("extra::resume","extra::replaced","foreign_test"):
            case(name,"pass","caught=true x=0")
        case("extra::reported","fail","test expectation failed")
        for name,after in [("same_file",not strict),("reported",True)]:
            r=run(Q,"test","--offline",*(["--release"] if release else []),"--lib","--",
                  "extra::"+name,"extra::z_later","--test-threads=1","--nocapture",
                  cwd=d,env={"RUSTFLAGS":"-Dwarnings"},ok=False)
            # The after-test sorts last.
            assert ("later ran" in r.stdout)==after,r.stdout[-1000:]
            assert ("STOPPED" in r.stdout)==(not after)
            print(d.name,name,"later ran",after,flush=True)
