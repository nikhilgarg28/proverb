#[path = "common/workspace.rs"]
mod workspace;
fn report(name:&str, o:std::process::Output) {
    let msg=String::from_utf8_lossy(&o.stderr);
    println!("=== {name} {}\n{}",o.status,msg.find("error[").map_or(if o.status.success(){""}else{&msg},|i|&msg[i..]));
}
#[test]
fn loans() {
    let w=workspace::Workspace::new();
    let root=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let probes=root.join("e-probe");
    let read=|p:&str| std::fs::read_to_string(probes.join(p)).unwrap();
    let base=std::fs::read_to_string(root.join("std/partial.prvb")).unwrap();
    let std=w.0.join("std");
    assert!(std::process::Command::new("cp").arg("-R").arg(root.join("std")).arg(&std).status().unwrap().success());
    let extra="\nuse foundation::mem::{same_array, view_mut_from};\nuse foundation::logical::trans;\n";

    let base=base.replace("open logic fn internal_opened", "pub open logic fn internal_opened");
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    let bridge=read("bridge");
    for n in ["row4","row5","row6","row7","derived.prvb"] {check(n,&bridge,&read(n));}
    let src=read("saved1");
    check("save",&src,&read("repeat_src.prvb"));
    let test=read("repeat_src.prvb")+"\nfn main() -> u32 { let _a = make<u32, 0>(); let _b = make<u32, 4>(); 42 }";
    let short=src.split("    let saved:").next().unwrap().replace("    gives(@(forall |j: Nat| j < N ==> snap!(out)[j] === T::nothing()))","")+"    a.finish()\n}\n";
    check("short",&short,&test);
    w.write("std/partial.prvb",base.clone()+&short);
    w.write("test.prvb",test);
    report("run",w.run(&["run","--std","std","test.prvb"]));
}
