use proverb_erase::{
    Local, LocalId, Op, Operand, Overflow, Place, Stmt, StmtId, Type, TypeId, Value,
    chapter13::{Erasure, Specialization},
};
use proverb_target::Target;
use proverb_testkit::{checked, run_ir_c, run_ir_native};

const SOURCE: &str = r#"
use std::partial::Partible;
use foundation::mem::{size_of, align_of};

#[repr(align(64))]
#[derive(Partible)]
struct Line { x: u8 }

#[derive(Partible)]
struct Row { line: Line, tail: u8 }

#[derive(Partible)]
struct Mix<T> { small: u8, wide: T, flag: bool, last: u16 }

#[repr(C)]
#[derive(Partible)]
struct Wire { x: u8, y: u32 }

#[repr(transparent)]
#[derive(Partible)]
struct Word { x: u32, mark: () }

#[repr(align(A))]
#[derive(Partible)]
struct Aligned<const A: usize> { x: u16 }

fn main() -> u32 {
    if size_of<Line>() == 64 && align_of<LinePartial>() == 64
        && size_of<Row>() == 128 && size_of<RowPartial>() == 128
        && size_of<Mix<u64>>() == size_of<MixPartial<u64>>()
        && size_of<Mix<()>>() == size_of<MixPartial<()>>()
        && align_of<Aligned<16>>() == 16 && align_of<AlignedPartial<16>>() == 16
        && align_of<Wire>() == align_of<WirePartial>()
        && size_of<Word>() == size_of<WordPartial>() { 42 } else { 0 }
}
"#;

#[test]
fn partial_offsets() {
    let target = Target::host();
    let mut ir = checked::with_program(SOURCE, target, |checked, main| {
        for d in checked
            .program()
            .structs
            .iter()
            .filter(|d| d.name.ends_with("Partial"))
        {
            if !d.name.starts_with("std::") {
                assert!(d.partial_of.is_some(), "no link on {}", d.name);
            }
        }
        let roots = checked.roots([main.as_str()]).unwrap();
        let mut ir = Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        ir.functions
            .iter_mut()
            .find(|f| f.name == main)
            .unwrap()
            .name = "main".into();
        ir
    })
    .unwrap();
    // offset_of! in source requires fixed layout. Ask each backend for
    // the offsets in the erased program, including C's own offsetof.
    let mut checks = vec![];
    let mut pairs = 0;
    for (i, t) in ir.types.iter().enumerate() {
        let Type::Struct(s) = t else { continue };
        let a = &ir.structs[*s];
        if !a.name.contains("Partial") {
            continue;
        }
        let name = a.name.replacen("Partial", "", 1);
        let (j, b) = ir
            .types
            .iter()
            .enumerate()
            .find_map(|(j, u)| match u {
                Type::Struct(k) if ir.structs[*k].name == name => Some((j, &ir.structs[*k])),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing {name}"));
        pairs += 1;
        assert_eq!(a.fields.len(), b.fields.len());
        let (x, y) = (TypeId(i), TypeId(j));
        checks.push((Operand::SizeOf(x), Operand::SizeOf(y)));
        checks.push((Operand::AlignOf(x), Operand::AlignOf(y)));
        for (n, f) in a.fields.iter().enumerate() {
            assert_eq!(f.name, b.fields[n].name);
            checks.push((Operand::OffsetOf(x, n), Operand::OffsetOf(y, n)));
        }
    }
    assert_eq!(pairs, 7, "{:?}", ir.structs);
    let ty = TypeId(ir.types.iter().position(|t| *t == Type::Bool).unwrap());
    let f = ir.functions.iter_mut().find(|f| f.name == "main").unwrap();
    let flag = Place::local(LocalId(f.locals.len()));
    f.locals.push(Local {
        name: "same".into(),
        ty,
    });
    for (x, y) in checks {
        let n = f.statements.len();
        f.statements.push(Stmt::Assign(
            flag.clone(),
            Value::Prim(Op::Eq, Overflow::Checked, x, y),
        ));
        f.statements.push(Stmt::Return(Operand::U32(0)));
        f.statements.push(Stmt::If(
            Operand::Read(flag.clone()),
            f.body.unwrap(),
            StmtId(n + 1),
        ));
        f.statements
            .push(Stmt::Block(vec![StmtId(n), StmtId(n + 2)]));
        f.body = Some(StmtId(n + 3));
    }
    assert_eq!(run_ir_c(&ir, false, true).unwrap(), "returns 42");
    for llvm in [false, true] {
        assert_eq!(run_ir_native(&ir, false, llvm).unwrap(), "returns 42");
    }
}

#[test]
fn only_the_link_opens() {
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let trial = r#"use foundation::mem::{reinterpret, reinterprets};
use foundation::logical::{subst, sym};
use std::heap::Slot;
logic fn full_image<T: ?Discard + ?Send>(s: Snap<Slot<T>>, v: Snap<T>, e: @(s === Slot::Init(v)),
    filled: @(forall |v: Snap<T>| reinterprets<Slot<T>, T>(Slot::Init(v), v))) -> @(reinterprets<Slot<T>, T>(s, v)) {
    subst(sym(e), |q: Snap<Slot<T>>| reinterprets<Slot<T>, T>(q, v), filled(v))
}

struct Point { x: u32, y: u64 }
struct PointPartial { x: Slot<u32>, y: Slot<u64> }
fn f(p: PointPartial, x: Snap<u32>, y: Snap<u64>) -> Point needs(ex: @(snap!(p).x === Slot::Init(x)), ey: @(snap!(p).y === Slot::Init(y)), a: @(forall |v: Snap<u32>| reinterprets<Slot<u32>, u32>(Slot::Init(v), v)), b: @(forall |v: Snap<u64>| reinterprets<Slot<u64>, u64>(Slot::Init(v), v))) { let hx: @(reinterprets<Slot<u32>, u32>(snap!(p).x, x)) = full_image<u32>(snap!(p).x, x, ex, a);
    let hy: @(reinterprets<Slot<u64>, u64>(snap!(p).y, y)) = full_image<u64>(snap!(p).y, y, ey, b);
    let v: Snap<Point> = Point { x: x, y: y };
    reinterpret(p, v) }
fn main() {}
"#;
    let derived = trial
        .replace(
            "struct Point {",
            "use std::partial::Partible;\n#[derive(Partible)]\nstruct Point {",
        )
        .replace("struct PointPartial { x: Slot<u32>, y: Slot<u64> }", "");
    let (_, p) = checked::finished(&derived, target, &lib).unwrap();
    let d = p
        .structs
        .iter()
        .find(|d| d.name.ends_with("::PointPartial"))
        .unwrap();
    assert!(d.partial_of.as_ref().unwrap().ends_with("::Point"));
    for bad in [
        trial.to_string(),
        derived.replace(
            "fn f(p: PointPartial",
            "#[derive(Partible)]\nstruct Other { x: u32, y: u64 }\nfn f(p: OtherPartial",
        ),
    ] {
        let e = checked::finished(&bad, target, &lib).err().unwrap();
        assert!(e.contains("elab.hole"), "{e}");
    }
}

#[test]
fn a_bound_or_handwritten_impl_does_not_supply_layout() {
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let source = r#"
use std::partial::{Partible, internal_images};
use foundation::mem::{layout_size, layout_align, reinterprets};

#[repr(C)]
pub struct Manual {}
impl Partible for Manual {
    type Partial = Manual;
    fn uninit() -> (p: Manual) gives(@(snap!(p) === Self::nothing())) { Manual {} }
    open logic fn nothing() -> Snap<Manual> { Manual {} }
    open logic fn full(p: Snap<Manual>) -> Prop { true }
    open logic fn opened(v: Snap<Manual>) -> Snap<Manual> { v }
    open logic fn value(p: Snap<Manual>, h: @(Self::full(p))) -> Snap<Manual> { p }
    logic fn opens(v: Snap<Manual>) -> @(Self::full(Self::opened(v))) { _ }
    logic fn closes(p: Snap<Manual>, h: @(Self::full(p))) -> @(Self::opened(Self::value(p, h)) === p) { _ }
    logic fn returns(v: Snap<Manual>) -> @(Self::value(Self::opened(v), Self::opens(v)) === v) { _ }
    #[attr(Erase)]
    fn converts() -> (
        to: @(forall |v: Snap<Self>| reinterprets<Self, Manual>(v, Self::opened(v))),
        from: @(forall |v: Snap<Self>| reinterprets<Manual, Self>(Self::opened(v), v)),
        size: @(layout_size<Manual>() === layout_size<Self>()),
        align: @(layout_align<Manual>() === layout_align<Self>()),
    ) {
        let _ # (_id) = internal_images<Manual, Manual, Manual>(
            |v: Snap<Manual>| v, |v: Snap<Manual>| v);
        let sz: @(layout_size<Manual>() === layout_size<Self>()) = _;
        let al: @(layout_align<Manual>() === layout_align<Self>()) = _;
        let to: @(forall |v: Snap<Self>| reinterprets<Self, Manual>(v, Self::opened(v))) = _;
        let from: @(forall |v: Snap<Self>| reinterprets<Manual, Self>(Self::opened(v), v)) = _;
        (to, from, sz, al)
    }
}
fn main() {}
"#;
    checked::finished(source, target, &lib).unwrap();
    for (name, fields, reason) in [
        ("Bound", "<T: Partible> { x: T }", "a `Partible` bound"),
        (
            "Custom",
            " { x: Manual }",
            "a handwritten `Partible` implementation",
        ),
    ] {
        let derived = format!("{source}\n#[derive(Partible)]\nstruct {name}{fields}");
        // Diagnose the field before trying the generated conversion proof.
        let error = checked::finished(&derived, target, &lib).err().unwrap();
        assert!(
            error.contains(&format!(
                "error[P0225]: cannot derive `Partible` for `{name}`"
            )),
            "{error}"
        );
        assert!(
            error.contains("field `x`") && error.contains(reason),
            "{error}"
        );
        assert_eq!(error.matches("error[").count(), 1, "{error}");
    }
}

#[test]
fn private_field_rejects_the_derive() {
    let source = include_str!("../../../../litmus/partial/private-field.reject.prvb");
    let e = checked::elaborated(source, Target::host()).err().unwrap();
    assert!(e.contains("less visible"), "{e}");
}

#[test]
fn generic_and_nested_pairs_require_the_field_images() {
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let source = r#"
use std::partial::{Partible, Slot};
use foundation::mem::{reinterpret, reinterprets};

#[derive(Partible)]
struct Inner<T> { x: T }
#[derive(Partible)]
struct Outer<T> { inner: Inner<T> }

fn close<T>(p: InnerPartial<T>, v: Snap<Inner<T>>) -> Inner<T>
    needs(h: @(reinterprets<Slot<T>, T>(snap!(p).x, v.x))) {
    reinterpret(p, v)
}

fn start<T>(v: Outer<T>, p: Snap<OuterPartial<T>>) -> OuterPartial<T>
    needs(h: @(reinterprets<Inner<T>, InnerPartial<T>>(snap!(v).inner, p.inner))) {
    reinterpret(v, p)
}
fn main() {}
"#;
    checked::finished(source, target, &lib).unwrap();
    for missing in source.lines().filter(|line| line.contains("needs(h:")) {
        let error = checked::finished(&source.replace(missing, "{"), target, &lib)
            .err()
            .unwrap();
        assert!(error.contains("elab.hole"), "{error}");
    }
}
