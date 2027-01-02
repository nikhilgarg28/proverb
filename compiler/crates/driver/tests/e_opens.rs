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
    let extra="\nuse foundation::mem::view_mut_from;\n\n";

    let base=if base.contains("fn written_slots") {base} else {base+"\nuse foundation::logical::trans;\n"};
    let base=base+extra;
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let m=read("expanded");
    let a="(forall |i: Nat| i < 2 ==> matches!(p. data [i], S ::partial ::Slot::Init(_)))";
    let b="matches!(p. flag , S ::partial::Slot::Init(_))";
    let pre="let p = Self::opened(v);";
    let pair="logic fn pair<p: Prop, q: Prop>(x: @(p), y: @(q)) -> @(p && q) { _ }";
    let point="let array: @(forall |i: Nat| i < 2 ==> matches!(p.data[i], S::partial::Slot::Init(_))) = part0;";
    let scalar="let scalar: @(matches!(p.flag, S::partial::Slot::Init(_))) = _;";
    for (k,v) in [
        ("at",format!("{pre} {point} {scalar} _")),
        ("pair",format!("{pre} {point} {scalar} pair(array,scalar)")),
        ("explicit",format!("{pre} {point} {scalar} let got: @({a} && {b}) = _; got")),
        ("sub",format!("{pre} {point} {scalar} prove!(_) by |g: foundation::proof::Goal| g.substitute().check()")),
        ("pair2",format!("{pre} {scalar} pair(part0,scalar)")),
    ] {
        check(k,"",&(m.replace("\n_ }\nlogic fn closes", &format!("\n{v} }}\nlogic fn closes"))+pair));
    }
    let wrapped = m.replace(a,"all(p.data)").replace("let part0 = S ::partial ::internal_array_opens < u32 , 2 > (v. data );","let part0: @(all(S::partial::internal_opened<u32, 2>(v.data))) = S::partial::internal_array_opens<u32, 2>(v.data);")
        +"open logic fn all(x: Snap<[S::partial::Slot<u32>; 2]>) -> Prop { forall |i: Nat| i < 2 ==> matches!(x[i], S::partial::Slot::Init(_)) }";
    check("wrapped","",&wrapped);
    check("bound","",&m.replace(a,"(forall |i: Nat| forall |h: @(i < 2)| matches!(p.data[i], S::partial::Slot::Init(_)))"));
}
