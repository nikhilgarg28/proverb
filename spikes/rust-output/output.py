"""Fixture packaging, the guarded test driver, and negative controls."""
from inputs import *
from comments import audit
OUT=WORK/"out"
WARN={"RUSTFLAGS":"-Dwarnings"}
DB=["hash","crc","bloom","blocks","numbers","foreign"]
CASES_TEST={"leveldb":[(case,0) for case in DB],"proof":[("index",0)],"packages":[("areas",0),("compute",13)],
            "floats":[("bits",7)],"native":[("link",42)],"words":[("offset",42)]}
DAMAGE={"leveldb":("util/hash.rs","wrapping_add","wrapping_sub","hash"),
        "packages":("src/shapes/lib.rs","wrapping_mul","wrapping_add","areas"),
        "native":("src/main.rs","unsafe { ffi::native_answer() }","unsafe { ffi::native_answer().wrapping_sub(1) }","link"),
        "words":("src/main.rs","memchr(12,","memchr(11,","offset"),
        "proof":("src/lib.rs","bytes[i]","bytes[i].wrapping_add(1)","index"),
        "floats":("src/main.rs","f.to_bits()","f as u64","bits")}

def change(file, old, new):
    text=file.read_text()
    assert old in text, (file, old)
    write(file,text.replace(old,new,1))

def link(d,name,cpp=False):
    change(d/"Cargo.toml","[package]",f'[package]\nlinks = "{name}"')
    extra='println!("cargo::rustc-link-lib=c++");' if cpp else ''
    write(d/"build.rs",f'''fn main() {{
    println!("cargo::rerun-if-changed=lib{name}.a");
    println!("cargo::rustc-link-search=native={{}}", env!("CARGO_MANIFEST_DIR"));
    println!("cargo::rustc-link-lib=static={name}");
    {extra}
}}
''')

def package(name,d):
    src=SRC/name
    if name=="packages": src=src/"app"
    if d.exists(): shutil.rmtree(d)
    run(Q,"run","--offline","--locked","-q","--",src,d)
    if name=="leveldb":
        # Small C++ hosts, linked to all 16 files. Test code has crate visibility.
        obj=WORK/"fixtures.o"
        run("c++","-std=c++17","-Wall","-Wextra","-Werror","-fno-exceptions","-I",src,
            "-c",HERE/"tests/leveldb.cc","-o",obj)
        run("ar","rcs",d/"libfixtures.a",obj)
        link(d,"fixtures",True)
        change(d/"Cargo.toml","[lib]",'[[bin]]\nname = "leveldb_checks"')
        write(d/"checks.rs",(HERE/"tests/leveldb.rs").read_text())
        with (d/"leveldb.rs").open("a") as f: f.write("\nmod checks;\nfn main() { checks::check() }\n")
        assert len(list(d.rglob("*.rs")))==20
    if name=="proof":
        file=d/"src/lib.rs"
        write(file,"#![no_std]\n"+file.read_text())
        write(d/"examples/index.rs",'''fn main() {
    assert_eq!(bounds::lookup(b"ab", 1), 98);
    assert_eq!(bounds::lookup(b"ab", 2), 999);
    assert_eq!(bounds::lookup(b"", usize::MAX), 999);
}''')
    if name=="native":
        link(d,"answer")
        shutil.copy(src/"libanswer.a",d)
        shutil.copy(src/"src/answer.h",d/"src")
    run("rustfmt","--edition","2024",*sorted(d.rglob("*.rs")))
    audit(name,d)
    if not (d/"Cargo.lock").exists(): run(Q,"generate-lockfile","--offline",cwd=d)

def outer(name):
    runner=WORK/"runners"/name
    if runner.exists(): shutil.rmtree(runner)
    write(runner/"Cargo.toml",f'[package]\nname = "check_{name}"\nversion = "0.1.0"\nedition = "2024"\n[workspace]\n')
    example=',"--example","index"' if name=="proof" else ''
    tests="".join(f'#[test]\nfn {case}() {{ check("{case}", {n}); }}\n' for case,n in CASES_TEST[name] if case!="areas")
    write(runner/"src/lib.rs",f'''#[cfg(test)]
mod tests {{
    fn check(case: &str, expected: i32) {{
        let mut cmd = std::process::Command::new(std::env::var_os("QCARGO").unwrap());
        cmd.current_dir("../../out/{name}");
        cmd.args(["run","--quiet","--offline","--locked"{example}]);
        if std::env::var_os("RELEASE_CHILD").is_some() {{ cmd.arg("--release"); }}
        let status = cmd.args(["--", case]).status().unwrap();
        assert_eq!(status.code(), Some(expected));
    }}
    {tests}
}}
''')
    return runner

def areas(d, release, broken=False):
    p=run(Q,"test","--locked","--offline",*(["--release"] if release else []),
          cwd=d,env=WARN,ok=False)
    if broken:
        assert p.returncode==101 and "0 passed; 1 failed" in p.stdout and "test areas ... FAILED" in p.stdout, p.stdout
    else:
        assert p.returncode==0 and "test areas ... ok" in p.stdout, p.stdout


def tests(name):
    d=OUT/name
    package(name,d)
    runner=outer(name)
    for release in (False, True):
        flags=["--release"] if release else []
        env=dict(WARN,QCARGO=Q)
        if release: env.update(RELEASE_CHILD="1")
        run(Q,"build","--offline","--locked",*flags,cwd=d,env=WARN)
        p=run(Q,"test","--offline","--lib","--","--test-threads=1",cwd=runner,env=env)
        if name=="packages": areas(d,release)
        assert f"ok. {len(CASES_TEST[name]) - int(name=='packages')} passed" in p.stdout
        print(name, "release" if release else "dev",len(CASES_TEST[name]),"passed",flush=True)
    if name=="proof":
        f=d/"examples/index.rs"
        old=f.read_text()
        try:
            write(f,'fn main() { let _ = bounds::at(b"", 0); }')
            p=run(Q,"build","--locked","--offline","--example","index",cwd=d,env=WARN,ok=False)
            assert p.returncode==101 and "E0603" in p.stdout,p.stdout
            print("direct proof call refused E0603")
            write(f,'fn main() { let _ = bounds::byte(b"", 0); }')
            p=run(Q,"build","--locked","--offline","--example","index",cwd=d,env=WARN,ok=False)
            assert p.returncode==101 and "E0603" in p.stdout,p.stdout
            print("ordinary pub fn refused E0603")
        finally: write(f,old)
    file,old,new,case=DAMAGE[name]
    save=(d/file).read_text()
    try:
        change(d/file,old,new)
        run(Q,"build","--locked","--offline","--release",cwd=d,env=WARN)
        if name=="packages":
            areas(d,True,True)
        else:
            p=run(Q,"test","--offline","--lib",case,cwd=runner,env=env,ok=False)
            assert p.returncode==101 and "0 passed; 1 failed" in p.stdout and "could not compile" not in p.stdout,p.stdout
        print(name,case,"mutation compiled, test failed")
    finally: write(d/file,save)
    if name=="packages":
        areas(d,True)
    else:
        p=run(Q,"test","--offline","--lib",case,cwd=runner,env=env)
        assert "1 passed" in p.stdout
    # Compare published Rust (including driver) and manifests, excluding archives.
    other=WORK/"again"/name
    package(name,other)
    def snapshot(root):
        return {f.relative_to(root): f.read_bytes() for f in root.rglob("*") if f.is_file() and f.suffix!=".a"}
    assert snapshot(d)==snapshot(other)
    shutil.rmtree(other)
    print(name,"restored, passed and identical",flush=True)

if __name__=="__main__":
    failures=[]
    for name in sys.argv[1:] or CASES:
        try: tests(name)
        except Exception as error:
            print(name,repr(error)[:1700],flush=True)
            failures.append(name)
    if failures: sys.exit(f"failed: {failures}")
