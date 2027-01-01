//! Exercise the execution boundary independently of the surface quote
//! lowerer. The signatures here stand in for its synthesized declarations.
//! Only the explicitly registered bodyless primitives have host behavior.
use proverb_elab::macro_code::{Guest, Operations};
use proverb_eval::{
    Budget,
    expressions::{Application, Expansion},
};
use proverb_resolve::{PackageSource, resolve};
use proverb_target::Target;
use proverb_typed::DeclKind;
use proverb_types::typed_out::{
    self,
    macro_code::{ArrayMethod, Inputs},
};

const SOURCE: &str = r#"
#[derive(Copy)] struct Field {}
#[derive(Copy)] struct Fields {}
#[derive(Copy)] struct Inits {}
enum Fetch { Present(Field), Missing }

fn empty() -> Inits { Inits {} }
fn entry(k: Field, v: Field) -> Inits { Inits {} }
fn join(a: Inits, b: Inits) -> Inits { a }
fn get(xs: Fields, i: usize) -> Fetch { Fetch::Missing }
fn tail(xs: Fields) -> Fields { xs }
fn reverse(xs: Fields) -> Fields { xs }

fn inline(xs: Fields) -> Inits {
    let mut out = empty();
    let mut rest = xs;
    while true {
        match get(rest, 0usize) {
            Fetch::Missing => break,
            Fetch::Present(f) => { out = join(out, entry(f, f)); }
        }
        rest = tail(rest);
    }
    out
}

fn part(f: Field) -> Inits { entry(f, f) }
fn fields_for(xs: Fields) -> Inits {
    let mut out = empty();
    let mut rest = xs;
    while true {
        match get(rest, 0usize) {
            Fetch::Missing => break,
            Fetch::Present(f) => {
                let next = part(f);
                out = join(out, next);
            }
        }
        rest = tail(rest);
    }
    out
}

fn extracted(xs: Fields) -> Inits {
    let result = fields_for(xs);
    result
}
struct Direction { reverse: bool }
fn ordered(xs: Fields, opts: Direction, subject_type: Field) -> Inits {
    if opts.reverse { fields_for(reverse(xs)) } else { fields_for(xs) }
}
fn backwards(xs: Fields) -> Inits { fields_for(reverse(xs)) }
fn twice(xs: Fields) -> Inits {
    let fields = fields_for(xs);
    join(fields, fields)
}
fn discard_first(xs: Fields) -> Inits {
    let _ = fields_for(reverse(xs));
    fields_for(xs)
}
"#;

fn compile(arity: usize) -> Result<Guest, String> {
    let r = resolve(PackageSource::from_example(SOURCE));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let mut runs = typed_out::emit_all(&r, &checked)
        .into_iter()
        .map(|(_, tree)| tree.unwrap())
        .collect::<Vec<_>>();
    let constructors = vec![
        ("example::empty", 0),
        ("example::entry", arity),
        ("example::join", 2),
    ];
    let arrays = vec![
        ("example::get".into(), ArrayMethod::Get { some: 0, none: 1 }),
        ("example::tail".into(), ArrayMethod::Tail),
        ("example::reverse".into(), ArrayMethod::Rev),
    ];
    for d in &mut runs {
        let name = d.path_of(d.path);
        if constructors.iter().any(|&(c, _)| c == name) || arrays.iter().any(|(a, _)| a == name) {
            let DeclKind::Fn(f) = &mut d.kind else {
                panic!()
            };
            f.body = None;
        }
    }
    Guest::compile(
        &r,
        Target::LITTLE_64,
        &runs,
        Operations {
            constructors,
            arrays: &arrays,
            ..Default::default()
        },
    )
    .map_err(|e| e.reason)
}

#[test]
fn ordinary_helpers_choose_the_result_before_placement() {
    let guest = compile(2).unwrap();
    for count in [0, 1, 4, 32] {
        let inputs = Inputs {
            rest: Some(count),
            ..Default::default()
        };
        let run = |name| guest.evaluate(name, &inputs, Budget::default()).unwrap();
        let direct = run("example::inline");
        assert_eq!(direct, run("example::extracted"));
        let expected = (0..count).collect::<Vec<_>>();
        assert_eq!(fields(&direct), expected);
        assert_eq!(
            fields(&run("example::backwards")),
            (0..count).rev().collect::<Vec<_>>()
        );
        assert_eq!(fields(&run("example::twice")), expected.repeat(2));
        assert_eq!(fields(&run("example::discard_first")), expected);
    }
    let err = guest
        .evaluate(
            "example::inline",
            &Inputs {
                rest: Some(8),
                ..Default::default()
            },
            Budget {
                steps: 1,
                ..Budget::default()
            },
        )
        .unwrap_err();
    assert!(err.reason.contains("step"), "{err:?}");
    assert!(
        compile(1)
            .err()
            .unwrap()
            .contains("invalid quote constructor")
    );
}

#[test]
fn declaration_options_leave_hidden_arguments_and_field_handles_intact() {
    use proverb_typed::place::Scalar;
    use proverb_types::typed_out::macro_code::{RecordValue, StructInput};
    let guest = compile(2).unwrap();
    let run = |options| {
        guest.evaluate(
            "example::ordered",
            &Inputs {
                fields: Some((
                    0,
                    StructInput {
                        fields: 3,
                        ..Default::default()
                    },
                )),
                options,
                ..Default::default()
            },
            Budget::default(),
        )
    };
    for (flag, order) in [(false, [3, 4, 5]), (true, [5, 4, 3])] {
        let expansion = run(Some(vec![Some(RecordValue::Scalar(Scalar::Bool(flag)))])).unwrap();
        assert_eq!(expansion.inputs, 6);
        assert_eq!(fields(&expansion), order);
    }
    assert!(run(None).is_err());
    assert!(run(Some(vec![None])).is_err());
    assert!(run(Some(vec![Some(RecordValue::Scalar(Scalar::Int(1)))])).is_err());
}

fn fields(expansion: &Expansion) -> Vec<u32> {
    use proverb_typed::place::{Piece, Sequence};
    let mut remaining = 1024;
    let mut sequence = Sequence::new(expansion.result);
    let mut result = vec![];
    let read = |index: u32| {
        let operation = index.checked_sub(expansion.inputs)?;
        let Application::Quote { template, splices } =
            expansion.applications.get(operation as usize)?
        else {
            return None;
        };
        match (*template, splices.as_ref()) {
            (0, []) => Some(Piece::Empty),
            (1, [dst, src]) if dst == src && *src < expansion.inputs => Some(Piece::One(*dst)),
            (2, [left, right]) => Some(Piece::Append(*left, *right)),
            _ => None,
        }
    };
    while let Some(field) = sequence.next_piece(&mut remaining, read).unwrap() {
        result.push(field);
    }
    result
}

/// Use the real std aliases, helper declarations, operator resolution
/// and generated constructors. Observe the actual lowered helper with
/// distinct inputs, since an empty sequence alone cannot reveal order.
#[test]
fn source_fragment_helpers_choose_the_operands() {
    use proverb_typed::place::Scalar;
    use proverb_types::typed_out::macro_code::{Expand, Program, Rejection};
    use std::sync::atomic::{AtomicBool, Ordering};
    static OBSERVED: AtomicBool = AtomicBool::new(false);

    fn inspect(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        assert!(program.templates.is_empty());
        let constructors = program
            .statements
            .iter()
            .map(|(name, holes)| (name.as_str(), *holes))
            .collect();
        let guest = Guest::compile(
            resolved,
            target,
            &program.runs,
            Operations {
                constructors,
                ..Default::default()
            },
        )?;
        let run = |both| {
            guest
                .evaluate(
                    "example::choose",
                    &Inputs {
                        constants: vec![(2, Scalar::Bool(both))],
                        ..Default::default()
                    },
                    Budget::default(),
                )
                .unwrap()
        };
        let second = run(false);
        assert_eq!(second.result, 1);
        assert!(second.applications.is_empty());
        let joined = run(true);
        let [Application::Quote { template, splices }] = &*joined.applications else {
            panic!("{joined:?}")
        };
        assert_eq!(program.statements[*template as usize].1, 2);
        assert_eq!(&**splices, &[1, 0]);
        assert_eq!(joined.result, joined.inputs);
        OBSERVED.store(true, Ordering::Relaxed);
        proverb_elab::macro_code::prepare(resolved, target, program)
    }

    let src = r#"
use std::macros::{Expr, Inits};
fn choose(a: Inits, b: Inits, both: bool) -> Inits {
    if both { b + a } else { b }
}
fn assemble(seed: Inits) -> Inits {
    let mut xs = Inits::new();
    xs += choose(seed, seed, true);
    xs
}
macro fn keep(x: Expr<u32>) -> Expr<u32> {
    let _ = assemble(Inits::new());
    x
}
fn main() -> u32 { keep!(43u32) }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let exported = typed_out::emit_all_using(&r, &checked, Some(inspect))
        .into_iter()
        .map(|(_, t)| t.unwrap())
        .collect::<Vec<_>>();
    assert!(OBSERVED.load(Ordering::Relaxed));
    assert_eq!(exported.len(), 1);
    assert_eq!(exported[0].path_of(exported[0].path), "example::main");
}

#[test]
fn helper_arguments_preserve_selected_parent_witnesses() {
    let src = r#"
use std::macros::Expr;
trait A { fn a(&self) -> u32; }
trait B: A { fn b(&self) -> u32; }
struct C { n: u32 }
impl A for C { fn a(&self) -> u32 { self.n } }
impl B for C { fn b(&self) -> u32 { 3u32 } }
fn make<U: B>(x: Expr<U>) -> Expr<u32> {
    `{ let v = $x; v.a().wrapping_add(v.b()) }`
}
fn relay<V: B>(x: Expr<V>) -> Expr<u32> { make(x) }
macro fn calc<T: B>(x: Expr<T>) -> Expr<u32> { relay(x) }
fn thru<T: B>(x: T) -> u32 { calc!(x) }
fn main() -> u32 { calc!(C { n: 40u32 }) }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let mut calls = 0;
    for (_, tree) in
        typed_out::emit_all_using(&r, &checked, Some(proverb_elab::macro_code::prepare))
    {
        let tree = tree.unwrap();
        if matches!(tree.path_of(tree.path), "example::main" | "example::thru") {
            calls += 1;
            assert!(
                !tree
                    .tys
                    .iter()
                    .any(|t| matches!(t, proverb_typed::Ty::Param(n) if n == "U" || n == "V"))
            );
        }
    }
    assert_eq!(calls, 2);
}
