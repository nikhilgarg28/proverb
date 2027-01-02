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

    let base=base+extra;
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    for name in ["withpost","arraypost","sizewrite","openedread"] {
        check(name,&read(name),&ready);
    }
    let read0=read("newread").replace("prove!(_) by |g: Goal| g.substitute().check();\n        let eq", "prove!(_) by |g: Goal| g.search(names!(slice_values));\n        let eq");
    check("search",&read0,&ready);
    let read1=read("newread").replace("let chosen: @(slice_values<T>(x, full) === map_slice<Slot<T>, T>(x, f, bound)) = prove!(_) by |g: Goal| g.substitute().check();", "let chosen: @(slice_values<T>(x, full) === map_slice<Slot<T>, T>(x, |s: Snap<Slot<T>>| payload<T>(s, seed), bound)) = prove!(_) by |g: Goal| g.open(names!(slice_values)).substitute().check();");
    check("expanded",&read1,&ready);
}
