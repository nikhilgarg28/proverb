"""Apply audited syntax and signature migrations to working programs and their controls."""
from pathlib import Path
import hashlib, json, sys

def migrate(before):
    # Restore evidence omitted while std lacked Structural. Keep the import
    # on the derive line to preserve source locations in the diagnostic audit.
    if b"#[derive(Copy, Literal)]" not in before:
        return migrate_syntax(before)
    if b"map(|r| if r.to" in before:
        before = migrate_syntax(before)
    case = json.loads(before)
    old = "#[derive(Copy, Literal)]"
    full = "#[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]"
    for path, code in case["files"].items():
        if old in code:
            code = code.replace(old, "use std::logical::{PartialEquiv, Equiv}; " + full, 1)
            case["files"][path] = code.replace(old, full)
    return (json.dumps(case, indent=2, ensure_ascii=False) + "\n").encode()


def migrate_syntax(before):
    # Narrowing a usize to a u32 needs a proof even in a declaring helper.
    # Keep the Tag result and the observation on the generated type. The
    # evaluator represents field counts by u32, so all views take this branch.
    if b"$(s.fields.len() as u32)" in before:
        old=b"Impl<S: Tag> { `impl Tag"
        assert before.count(old)==1
        return before.replace(old,rb"Impl<S: Tag> {\n    let n = s.fields.len();\n    `impl Tag").replace(
            b"$(s.fields.len() as u32)", b"$(if n <= 4294967295usize { n as u32 } else { 0u32 })")
    # An expression can be a literal. Current Proverb borrows only places.
    # Evaluate the splice once, then borrow the local for Show::show.
    if b'join shows each argument' in before:
        old=b'parts += `$out = $out.wrapping_add(Show::show(&$b).len());`;'
        assert before.count(old)==1
        # A direct method call on the accessor result currently reports P0300.
        assert before.count(b'macro fn join(')==1
        before=before.replace(b'macro fn join(', rb'fn length(text: &str) -> usize { text.len() }\nmacro fn join(')
        return before.replace(old,b'parts += `let value = $b; $out = $out.wrapping_add(length(&Show::show(&value)));`;')
    # Bare fields have no trait methods. State the exact bound, preserving
    # the shorthand selector, borrowed receiver and u32 field under test.
    if b"macro fn cloner<S>" in before:
        assert before.count(b"$me.$f.clone()")==1
        return before.replace(b"Var, Inits};",b"Var, Inits, FieldOf};").replace(
            b"for f in s.fields { inits += `$f:", b"for field in s.fields { let f: Some<|T: Clone| -> FieldOf<S, T>> = field.require(); inits += `$field:")
    # A type comparison cannot change the abstract return type of a
    # method. Keep the getter valid in both variants and isolate ==.
    if b"macro fn int_getters<S>" in before:
        old=b"-> u32 { self.$f }"
        new=b"-> &$(f.ty) { &self.$f }"
        assert before.count(old)+before.count(new)==1
        return before.replace(old,new)
    # Landed main has no mutual Box snapshots, even in a written impl.
    # Preserve Option and both recursive Same obligations through Ptr.
    if b"struct A { id: u32, b: Option<Box<B, Malloc>> }" in before:
        for t in (b"T",b"A",b"B"):
            boxed=b"Box<"+t+b", Malloc>"
            assert before.count(boxed)==1
            before=before.replace(boxed,b"Ptr<"+t+b">")
        return before
    # A forwarded result is abstract, possibly linear and non-Send. Keep the result
    # type but lose equality evidence through an unconstrained call.
    if b"macro fn forward(name: Name, f: Fn)" in before and b"fn id(x: u32)" in before:
        case=json.loads(before)
        code=case["files"]["app/main.prvb"]
        assert code.count("macro fn forward")==1
        code=code.replace("macro fn forward", "fn opaque<T: ?Discard + ?Send>(value: T) -> T { value }\nmacro fn forward")
        case["files"]["app/main.prvb"]=code.replace("{ 0u32 }", "{ opaque($f($(f.arguments))) }")
        return (json.dumps(case,indent=2,ensure_ascii=False)+"\n").encode()
    # A statement quote cannot capture a local declared by a separate
    # method quote. Bind and read the same handle on both sides.
    if b"macro fn total_len<S>" in before:
        case=json.loads(before)
        code=case["files"]["app/main.prvb"]
        assert code.count("let mut total =")==code.count("let mut adds:")==1
        code=code.replace("let mut adds:", 'let total: Var<usize> = Var::new("total");\n    let mut adds:')
        code=code.replace("total = total.", "$total = $total.")
        case["files"]["app/main.prvb"]=code.replace("let mut total =", "let mut $total =").replace("; total }", "; $total }")
        return (json.dumps(case,indent=2,ensure_ascii=False)+"\n").encode()
    # Current Model contracts need the projection bound. The generated
    # relation joins fields from the left, without an extra true. Capture
    # the field guarantee, prove each step with lemmas and return explicit
    # evidence. Leave the exact omission in each negative (see delta.py).
    if b"trait Same: Model {" in before:
        case=json.loads(before)
        code=case["files"]["app/main.prvb"]
        assert code.count("trait Same: Model {")==1
        code=code.replace("trait Same: Model {","trait Same: Model where std::logical::ModelOf<Self>: std::logical::PartialEquiv {")
        start=code.index("logic fn same_nil" if "logic fn same_nil" in code else "macro fn same")
        end=code.index("\n}\n",code.index("macro fn same"))+3
        proof=Path(__file__).with_name("same.prvb").read_text()
        if "macro fn same<S>" in code:
            proof=proof.replace("S: DerivedModel","S")
        if "macro.template.proof" in case["spec"] and "macro.derive" not in case["spec"]:
            proof=proof.replace("S: DerivedModel","S").replace("            let proof = prove!($value <==> unfold!($me == $other)) by $law;\n","")
            proof=proof.replace(" # (proof)", "" if "error" in case else " # ($law)")
        code=code[:start]+proof+code[end:]
        code=code.replace("Impl, Expr, Var};","Impl, Expr, Var, Stmts, concat};")
        if "macro.template.proof" in case["spec"] and "macro.derive" not in case["spec"]:
            code=code.replace("use std::logical::{PartialEquiv, Equiv};\n","").split("impl Same for u32")[0].rstrip()+"\n"
        if "struct Meters" in code:
            if "use std::logical::{PartialEquiv, Equiv};" not in code:
                code="use std::logical::{PartialEquiv, Equiv};\n"+code
            code=code.replace("derive Same using same;", "impl Same for u32 {\n    fn same(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) { self == other }\n}\n\nderive Same using same;")
        case["files"]["app/main.prvb"]=code
        return (json.dumps(case,indent=2,ensure_ascii=False)+"\n").encode()
    # Keep both forward references to generated types. The old pair
    # contains itself by value through Option, so has no finite layout.
    if b"struct A { b: BBuilder }" in before:
        assert before.count(b": ABuilder }") == before.count(b": BBuilder }") == 1
        return before.replace(b": ABuilder }", b": Ptr<ABuilder> }").replace(b": BBuilder }", b": Ptr<BBuilder> }")
    assert before.count(b"map(|r| if r.to") == 1
    return before.replace(b"map(|r| if r.to", b"map([f] |r| if r.to")

def digest(data):
    return hashlib.sha256(data).hexdigest()

if __name__ == "__main__":
    source = Path(sys.argv[1]).resolve()
    dest = Path(sys.argv[2])
    assert not dest.is_symlink()
    dest.mkdir(exist_ok=True)
    manifest = json.loads(Path(__file__).with_name("migrations.json").read_text())
    for old in sorted(source.glob("*.json")):
        out = dest / old.name
        key = "repairs/"+old.name if source.name=="repairs" else old.name
        if key not in manifest:
            if not out.exists(): out.symlink_to(old)
            assert out.resolve() == old
            continue
        before = old.read_bytes()
        after = migrate(before)
        assert [digest(before),digest(after)] == manifest[key]
        assert not out.is_symlink()
        out.write_bytes(after)
