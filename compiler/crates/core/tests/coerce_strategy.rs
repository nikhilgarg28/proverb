//! Even a broken strategy must supply a derivation from the given facts.
use proverb_core::chapter13::{
    Ty,
    coerce::{Context, Side, Step, compare},
};

struct Suggest {
    row: Option<usize>,
    attempts: Vec<[bool; 7]>,
}

impl Context for Suggest {
    fn field(&mut self, t: &Ty) -> Option<Ty> {
        if t == &wrapper() {
            Some(Ty::Bool)
        } else {
            None
        }
    }

    fn same_type_id(&self, _: &Ty, _: &Ty) -> bool {
        false
    }

    fn coerces(&self, _: &Ty, _: &Ty) -> bool {
        false
    }

    fn choose(&mut self, options: [bool; 7]) -> Option<usize> {
        self.attempts.push(options);
        self.row
    }
}

fn wrapper() -> Ty {
    Ty::Param {
        name: "Visible".into(),
    }
}

#[test]
fn a_strategy_cannot_invent_identity_a_type_id_or_a_fact() {
    for row in [
        None,
        Some(0),
        Some(1),
        Some(2),
        Some(4),
        Some(5),
        Some(6),
        Some(usize::MAX),
    ] {
        let mut cx = Suggest {
            row,
            attempts: vec![],
        };
        assert!(compare(&mut cx, &wrapper(), &Ty::Bool).is_err());
        assert_eq!(
            cx.attempts,
            [[false, false, false, true, false, false, false]]
        );
    }
}

#[test]
fn opening_a_visible_wrapper_does_not_open_its_field() {
    let mut cx = Suggest {
        row: Some(3),
        attempts: vec![],
    };
    assert_eq!(
        compare(&mut cx, &wrapper(), &Ty::Bool),
        Ok(Step::Field(Side::Source, Box::new(Step::Identical)))
    );
    assert!(compare(&mut cx, &wrapper(), &Ty::Char).is_err());
    assert_eq!(cx.attempts.len(), 2);
}

#[test]
fn a_failed_choice_cannot_be_reused() {
    // The outer lengths agree, but the inner comparison fails. A join
    // would succeed. Repeatedly requesting element comparison must stop.
    use proverb_core::chapter13::Len;
    let array = |ty, n| Ty::Array {
        elem: Box::new(ty),
        len: Len::Lit { n },
    };
    let mut cx = Suggest {
        row: Some(2),
        attempts: vec![],
    };
    let a = array(array(Ty::Bool, 1), 3);
    let b = array(Ty::Bool, 3);
    assert!(compare(&mut cx, &a, &b).is_err());
    assert_eq!(cx.attempts.len(), 2);
    assert!(cx.attempts[0][2]);
    assert!(!cx.attempts[1][2]);
    assert!(cx.attempts[1][4]);
}
