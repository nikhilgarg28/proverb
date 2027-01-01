"""One print, two thin Rust packages. Control: independently compiled copies."""
from trials import WORK, HERE, Q, run, write, proverb
import shutil

D=WORK/"shared"
OUT=D/"generated"
WARN={"RUSTFLAGS":"-Dwarnings"}

def crate(name, deps=""):
    d=D/name
    write(d/"Cargo.toml",f'''[package]
name="{name}"
version="0.1.0"
edition="2024"
[workspace]
[dependencies]
{deps}''')
    return d

def main():
    if D.exists(): shutil.rmtree(D)
    shutil.copytree(HERE/"shared", D/"source")
    root=D/"source/joined"
    proverb("check",root,"--offline")
    proverb("build",root,"--offline","--backend","c","--profile","release","-o",D/"c-app")
    assert run(D/"c-app",ok=False).returncode==42
    print("checked diamond, C 42",flush=True)
    run(Q,"run","--offline","--locked","-q","--",root,OUT)
    # The synthetic root just selects both libraries. Retain the three
    # printed modules unchanged. Expose the two reviewed library modules.
    src=OUT/"src"
    assert len(list(src.rglob("common/lib.rs")))==1
    assert "pub(crate) fn checked(" in (src/"common/lib.rs").read_text()
    (src/"main.rs").unlink()
    write(src/"lib.rs",'''#[path="common/lib.rs"]
mod common;
pub use common::Token;
#[path="parser/lib.rs"]
pub mod parser;
#[path="reader/lib.rs"]
pub mod reader;
''')
    crate("generated")
    run("rustfmt","--edition","2024",src/"lib.rs")
    assert all("unsafe" not in f.read_text() for f in src.rglob("*.rs"))
    for name in ["parser","reader"]:
        thin=crate(name,'generated={path="../generated"}\n')
        write(thin/"src/lib.rs",f"pub use generated::{name}::*;\npub use generated::Token;\n")
    app=crate("client",'parser={path="../parser"}\nreader={path="../reader"}\n')
    client=app/"src/main.rs"
    write(client,'''fn main() {
    let parsed: parser::Token = parser::parse(42);
    let shared: reader::Token = parsed;
    assert_eq!(reader::read_token(shared),42);
    assert_eq!(reader::read_token(parser::parse(256)),0);
    println!("42 0");
}
''')
    def cargo(*args):
        return run(Q,*args,"--offline",cwd=app,env=WARN,ok=False)
    for flags in ([],["--release"]):
        p=cargo("run",*flags)
        assert p.returncode==0 and "42 0" in p.stdout,p.stdout
        print("joined",flags,"42 0",flush=True)
    text=client.read_text()
    try:
        write(client,"fn main() { let _ = parser::checked(256); }\n")
        p=cargo("check")
        assert p.returncode==101 and "E0425" in p.stdout,p.stdout
        print("proof function absent from thin crate E0425",flush=True)
    finally:
        write(client,text)
    # Same printed text, two independent Cargo package identities.
    # Replicate the entire implementation here so the only change is identity.
    for name in ["parser","reader"]:
        package=name+"_impl"
        twin=crate(package)
        shutil.copytree(src,twin/"src")
        crate(name, f'generated={{package="{package}",path="../{package}"}}\n')
    p=cargo("check")
    assert p.returncode==101 and "E0308" in p.stdout,p.stdout
    print("independent implementations refused E0308",flush=True)
    for name in ["parser","reader"]: crate(name,'generated={path="../generated"}\n')
    assert cargo("run").returncode==0

if __name__=="__main__": main()
