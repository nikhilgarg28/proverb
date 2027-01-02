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
    for n in ["nread","directread","paired"] { check(n,&read(n),&ready); }
    let orig=read("stdslice");
    for name in ["_","prove!(_) by |g: Goal| g.search(names!())","prove!(_) by |g: Goal| g.substitute().check()"] {
        let change=orig.replace("let eq: @(y === map_slice<Slot<T>, T>(x, f, bound)) = prove!(_) by |g: Goal| g.substitute().check();",&format!("let eq: @(y === map_slice<Slot<T>, T>(x, |s: Snap<Slot<T>>| payload<T>(s, seed), bound)) = {name};"));
        check(name,&change,&ready);
    }
    let with_length=read("nread").replace("let chosen: @(slice_values<T>(n, x, full, size) ===", "let eq: @(y ===").replace("let eq: @(y === map_slice<Slot<T>, T>(x, f, bound)) = trans(selected, chosen);","");
    check("with_length",&with_length,&ready);
    check("size",&read("newwrite").replace("    view_mut_from<","    let size: @(forall |y: Snap<[T]>| length(snapshots(write(y))) === length(snapshots(y))) = |y: Snap<[T]>| { let _p = points(y); _ };\n    view_mut_from<"),&ready);
}
