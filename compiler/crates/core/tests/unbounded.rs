use proverb_core::intern::{EQ, MUL, Names};
use proverb_core::{
    Term, search,
    store::{G, Node, Ops, Store},
};

fn app(op: &str, a: Term, b: Term) -> Term {
    Term::App(
        Box::new(Term::App(Box::new(Term::Const(op.into())), Box::new(a))),
        Box::new(b),
    )
}
#[test]
fn rewriting_can_make_a_product_exceed_u64() {
    let d = Term::Var("d".into());
    let fact = app(
        "le",
        Term::Nat(1),
        app(
            "mul",
            Term::Nat(3),
            app("mul", Term::Nat(1 << 62), d.clone()),
        ),
    );
    let facts = [
        Term::App(Box::new(Term::Const("not".into())), Box::new(fact)),
        app("eq", d, Term::Nat(4)),
    ];
    assert!(search::answer(&facts, &Term::Bool(false)).0);
    assert!(!search::answer(&[], &Term::Bool(false)).0);
}
#[test]
fn large_values_are_reinterned_across_stores_and_normalized() {
    let mut a = Store::default();
    let large = a.big_nat("340282366920938463463374607431768211456".parse().unwrap());
    let mut b = Store::default();
    b.big_nat("18446744073709551616".parse().unwrap());
    let imported = b.import(&a, G(large), &mut |_| None);
    let expected = b.big_nat("340282366920938463463374607431768211456".parse().unwrap());
    assert_eq!(imported, expected);
    let one = b.big_nat(1u32.into());
    assert_eq!(b.node(one), Node::Nat(1));
    let product = b.mk2(MUL, imported, one);
    let eq = b.mk2(EQ, product, expected);
    let result = b.eval(eq, &Ops::default());
    assert_eq!(b.node(result), Node::Bool(true));
}
#[test]
fn unbounded_wire_values_roundtrip_without_float_conversion() {
    let json = r#"{"BigNat":"340282366920938463463374607431768211457"}"#;
    let t: Term = serde_json::from_str(json).unwrap();
    assert_eq!(serde_json::to_string(&t).unwrap(), json);
    let mut names = Names::default();
    let mut store = Store::default();
    let a = store.lower_term(&t, &mut |s| names.intern(s));
    assert!(store.is_nat(a));
    assert!(!search::answer(&[], &app("eq", t, Term::Nat(1))).0);
    assert!(serde_json::from_str::<Term>(r#"{"BigNat":"-1"}"#).is_err());
}
#[test]
fn linear_reasons_with_values_past_u64() {
    let x = Term::Var("x".into());
    let past = |n: &str| Term::BigNat(n.parse().unwrap());
    let fact = app(
        "lt",
        x.clone(),
        past("340282366920938463463374607431768211473"),
    );
    let proved = app(
        "le",
        x.clone(),
        past("340282366920938463463374607431768211472"),
    );
    let not_proved = app("le", x, past("340282366920938463463374607431768211471"));
    assert_eq!(
        search::answer(std::slice::from_ref(&fact), &proved),
        (true, true)
    );
    assert!(!search::answer(&[fact], &not_proved).0);
}
