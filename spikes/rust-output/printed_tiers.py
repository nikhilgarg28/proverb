"""Check, print and run three kinds of library with and without a Rust call."""
from trials import *
import shutil

def trial(tier, dep):
    name = tier + ("_rust" if dep else "_plain")
    root = WORK/"printed_tiers"/name
    if root.exists(): shutil.rmtree(root)
    d, out = root/"in", root/"out"
    manifest = f'[package]\nname = "{name}"\nversion = "0.1.0"\n'
    imports = rights = ""
    call = "n.wrapping_add(40)"
    if dep:
        shutil.copytree(HERE/"tests/words/helpers", d/"helpers")
        manifest += '[dependencies.rust]\nhelpers = { path = "helpers" }\n'
        imports += "use rust::helpers::answer;\nuse std::perm::{Abort, Globals, Heap};\nuse std::thread::{Deadlock, Spawn};\n"
        rights = " needs(&Abort, &Heap, &Globals, &Spawn, &Deadlock)"
        call = "answer(n)"
    if tier == "alloc":
        if not dep:
            imports += "use std::perm::{Heap, Abort};\n"
            rights = " needs(&Heap, &Abort)"
        imports += "use std::vec::Vec;\n"
        body = f"""
    let mut v: Vec<u32, Malloc> = Vec::new();
    v.push({call}).or_abort();
    let len = v.len();
    v.clear();
    v.deinit();
    u32::truncate(len)
"""
        expected = 1
    elif tier == "std":
        if not dep:
            imports += "use std::perm::Abort;\n"
            rights = " needs(&Abort)"
        imports += "use std::ops::abort;\n"
        body = f"if n == 0 {{ abort(); }} {call}"
        expected = 42
    else:
        body, expected = call, 42
    write(d/"Proverb.toml", manifest)
    write(d/"src/lib.prvb", imports + f"pub fn value(n: u32) -> u32{rights} {{ {body} }}\n")
    proverb("check", d, "--offline")
    run(Q,"run","--offline","--locked","-q","--",d,out)
    source = out/"src/lib.rs"
    printed = source.read_text()
    if dep: assert "use helpers::answer;" in printed
    if tier == "std": assert "std::process::abort()" in printed
    else: assert "std::" not in printed
    if tier == "alloc": assert "v.push(" in printed
    # The test launcher is the only additional entry. The executable supplies
    # the runtime. It calls a fixed test, never an unrestricted value(n).
    prelude = "" if tier=="std" else "#![no_std]\n"
    if tier=="alloc": prelude += "extern crate alloc;\nuse alloc::vec::Vec;\n"
    write(source, prelude + printed + f"\npub fn sample() {{ assert_eq!(value(2), {expected}); }}\n")
    write(out/"examples/run.rs", f"fn main() {{ {name}::sample() }}\n")
    if not (out/"Cargo.lock").exists(): run(Q,"generate-lockfile","--offline",cwd=out)
    for cmd in (["build","--lib"],["run","--example","run"]):
        run(Q,*cmd,"--locked","--offline","--release",cwd=out,env={"RUSTFLAGS":"-Dwarnings"})
    print(name, "checked, built, ran", expected, flush=True)

if __name__=="__main__":
    for tier in ("core","alloc","std"):
        for dep in (False,True): trial(tier,dep)
