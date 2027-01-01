"""Use a no_std final crate to test what a library really brings into the link."""
from panic import *

def build():
    base = WORK/"tiers"
    if base.exists(): shutil.rmtree(base)
    for tier in ("core","alloc","std"):
        for dep in (False,True):
            name = tier+("_dep" if dep else "_alone")
            d = base/name
            fun = "n.wrapping_add(1)"
            manifest = ABORT+"[lib]\ndoctest = false\n"
            if dep:
                package(base/"tiny","tiny","",f"#![no_std]\npub fn next(n:u32)->u32 {{ {fun} }}")
                manifest+='[dependencies]\ntiny = { path="../tiny" }\n'
                fun="tiny::next(n)"
            code = {"core":f"pub fn value(n:u32)->Option<u32> {{ Some({fun}) }}",
                    "alloc":f"extern crate alloc;\npub fn value(n:u32)->Option<u32> {{ let v=alloc::vec![{fun}]; v.first().copied() }}",
                    "std":f"pub fn value(n:u32)->Option<u32> {{ std::hint::black_box(std::thread::current()); Some({fun}) }}"}[tier]
            if tier != "std": code="#![no_std]\n"+code
            package(d,name,manifest,code+'\n#[test] fn t(){ assert_eq!(value(41), Some(42)); assert!(cfg!(panic="unwind")); }')
            cargo(d,"build --release",0,RUSTFLAGS="-Dwarnings")
            cargo(d,"test --lib",0,RUSTFLAGS="-Dwarnings")
            # A no_std staticlib with its own panic handler, but no global allocator.
            probe=base/("link_"+name)
            package(probe,"link_"+name,ABORT+'[lib]\ncrate-type=["staticlib"]\n[dependencies]\n' +
                    f'{name} = {{path="../{name}"}}\n','''#![no_std]
#[panic_handler] fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
#[unsafe(no_mangle)] pub extern "C" fn probe(n: u32) -> u32 {
    NAME::value(n).unwrap()
}'''.replace("NAME", name))
            p=cargo(probe,"build --release",0 if tier=="core" else 101)
            if tier=="alloc": assert "global memory allocator" in p
            if tier=="std": assert "panic_impl" in p
    # A crate can be marked no_std while loading std via an ordinary dependency.
    package(base/"sneaky","sneaky",ABORT+'[dependencies]\nstd_alone={path="../std_alone"}',
            "#![no_std]\npub use std_alone::value;")
    cargo(base/"sneaky","build --release",0)
    write(probe/"Cargo.toml",(probe/"Cargo.toml").read_text().replace('std_dep = {path="../std_dep"}','std_dep = {package="sneaky",path="../sneaky"}'))
    assert "panic_impl" in cargo(probe,"build --release",101)

if __name__=="__main__": build()
