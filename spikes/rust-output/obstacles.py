"""Try natural extensions of the byte-identical subset and record the first difference."""
from selfprint import HERE, RC, Q, WORK, run, write, proverb, compare
import shutil, sys

PROBES = {
    "plain_add": "fn eval(x: u32) -> u32 { x + 1 }",
    "deref": "fn eval(x: &u32) -> u32 { *x }",
    "reference": "fn eval(x: &u32) -> &u32 { x }",
    "slice_ref": "fn eval(x: &[u32]) -> usize { x.len() }",
    "unchecked_index": "fn eval(data: &[u32], i: usize) -> u32 { data[i] }",
    "shift_count": "fn eval(x: u32, n: u32) -> u32 { x >> n }",
    "ordinary_pub": "pub fn eval(x: u32) -> u32 { x }",
    "constant": "const MASK: u32 = 15;\nfn eval(x: u32) -> u32 { x & MASK }",
    "extern_rust": 'pub extern "Rust" fn eval(x: u32) -> u32 { x }',
    "copy": "#[derive(Clone, Copy)]\nstruct Word { x: u32 }\nfn eval(w: Word) -> u32 { w.x }",
    "as_u8": "fn eval(x: u32) -> u8 { x as u8 }",
    "suffix": "fn eval() -> u32 { let n = 7; n }",
    "trailing": "fn eval(x: u32) -> u32 {\n    x // keep this here\n}",
}
PROBES.update({f.stem: f.read_text() for f in sorted((HERE / "candidates").glob("*.prvb"))})
for name,body in PROBES.items():
    if sys.argv[1:] and name not in sys.argv[1:]: continue
    d=WORK/"obstacles"/name
    if d.exists(): shutil.rmtree(d)
    write(d/"Proverb.toml",'[package]\nname="probe"\nversion="0.1.0"\n')
    src=d/"src/lib.prvb"
    write(src,body+"\n")
    run("rustfmt","--edition","2024",src)
    run(*RC,"--crate-type=lib","-Adead_code","--emit=metadata",src,"-o",d/"lib.rmeta")
    r=proverb("check",d,"--offline",ok=False)
    if r.returncode:
        print(name, "input",r.stdout.split("on by default")[-1].strip()[:350],flush=True)
        continue
    out=d/"printed"
    r=run(Q,"run","--offline","--locked","-q","--",d,out,ok=False)
    if r.returncode:
        print(name,"printer",r.stdout[-360:],flush=True)
        continue
    rust=out/"src/lib.rs"
    run("rustfmt","--edition","2024",rust)
    try: compare(src,rust)
    except ValueError as e: print(name,e,flush=True)
    else: print(name,"identical (not run)",flush=True)
