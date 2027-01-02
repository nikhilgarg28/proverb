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
    for n in ["shared.prvb","post.prvb","implicit.prvb"] {
        w.write(n,read(n));
        report(n,w.run(&["check",n]));
    }
    let base=std::fs::read_to_string(root.join("std/partial.prvb")).unwrap();
    let std=w.0.join("std");
    assert!(std::process::Command::new("cp").arg("-R").arg(root.join("std")).arg(&std).status().unwrap().success());
    let extra="\nuse foundation::mem::{same_array, view_mut_from};\nuse foundation::logical::trans;\n";
    let laws=read("arrlaws");
    let mutable=read("arrmut");
    let direct=mutable.split("        let r = &mut").next().unwrap().split("        gives(").next().unwrap().to_string()+"    {\n"+mutable.split("    {\n").nth(1).unwrap().split("        let r = &mut").next().unwrap()+"        view_mut_from<[Slot<T>; N], [T; N]>(&mut self, start, write) # (_, first, one, _, _)\n    }\n}\n";
    for (n,source) in [("laws",laws.clone()),("direct",laws.clone()+&direct),("mut",laws+&mutable),("slice",read("stdslice")),("repeat",read("stdrepeat")),("slice_write",read("stdwrite"))] {
        w.write("std/partial.prvb",base.clone()+extra+&source);
        report(n,w.run(&["check","--std","std","shared.prvb"]));
    }
}
