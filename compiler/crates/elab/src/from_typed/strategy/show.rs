//! Terms in the words of the program, for the goal that a strategy was left
//! with. A form with no short spelling is `..`.

use proverb_core::chapter13 as c;

use c::TmTree as Tm;

use super::super::holes::instantiate;
use super::super::search::{prop, spine};
use super::term::{Context, Form, Logic, boolean, closed};

/// How tightly the operators of a term bind, the loosest first.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Tight {
    Quantifier,
    Implies,
    Or,
    And,
    Compare,
    Sum,
    Product,
    Not,
    Whole,
}

pub(super) struct Show<'s, 'a, 'p> {
    pub logic: &'s mut Logic<'a, 'p>,
    pub l: Context,
    /// What the program calls the locals that are named otherwise here.
    pub names: &'s [(String, String)],
}

impl Show<'_, '_, '_> {
    pub fn term(&mut self, t: &Tm) -> String {
        self.at(t, Tight::Quantifier)
    }

    /// `t` as an operand of an operator that binds as tightly as `least`.
    fn at(&mut self, t: &Tm, least: Tight) -> String {
        let (text, tight) = self.written(t);
        if tight < least {
            format!("({text})")
        } else {
            text
        }
    }

    /// `a op b`, whose operands bind at least as tightly as these.
    fn infix(&mut self, (a, left): (&Tm, Tight), op: &str, (b, right): (&Tm, Tight)) -> String {
        let (a, b) = (self.at(a, left), self.at(b, right));
        format!("{a} {op} {b}")
    }

    /// `a op b op c` is `(a op b) op c`.
    fn chain(&mut self, a: &Tm, op: &str, b: &Tm, tight: Tight) -> (String, Tight) {
        let next = match tight {
            Tight::Or | Tight::And => tight,
            Tight::Sum => Tight::Product,
            _ => Tight::Not,
        };
        (self.infix((a, tight), op, (b, next)), tight)
    }

    fn compare(&mut self, a: &Tm, op: &str, b: &Tm) -> (String, Tight) {
        let text = self.infix((a, Tight::Sum), op, (b, Tight::Sum));
        (text, Tight::Compare)
    }

    fn not(&mut self, p: &Tm) -> (String, Tight) {
        (format!("!{}", self.at(p, Tight::Whole)), Tight::Not)
    }

    fn written(&mut self, t: &Tm) -> (String, Tight) {
        let whole = |text: String| (text, Tight::Whole);
        match self.logic.form(t) {
            Form::Local(x) => whole(self.local(&x)),
            Form::Bound(_) => whole("_".into()),
            Form::Number(n) => whole(n),
            Form::Name(t) => match spine(&t) {
                Some(("Bool.true", ..)) => whole("true".into()),
                Some(("Bool.false", ..)) => whole("false".into()),
                Some((name, _, _)) => whole(source_name(name)),
                None => whole("..".into()),
            },
            // a condition that holds is what it decides
            Form::Same(a, b) => match self.decided(&a) {
                None if b == boolean(true) && (a == b || a == boolean(false)) => self.written(&a),
                Some(said) if b == boolean(true) => said,
                Some(_) if b == boolean(false) => self.not(&a),
                _ => self.compare(&a, "===", &b),
            },
            Form::If(c, a, b) => {
                let (c, a, b) = (self.term(&c), self.term(&a), self.term(&b));
                (
                    format!("if {c} {{ {a} }} else {{ {b} }}"),
                    Tight::Quantifier,
                )
            }
            Form::Both(p, q) => self.chain(&p, "&&", &q, Tight::And),
            Form::Forall(a, p) => self.forall(&a, &p),
            Form::Call(..) => self.call(t),
            Form::Unlisted => self.unlisted(t),
        }
    }

    fn local(&self, x: &str) -> String {
        if let Some((_, name)) = self.names.iter().find(|(y, _)| y == x) {
            return name.clone();
        }
        // a value that a step introduced, or the program's own name
        match x.strip_prefix(super::NEW) {
            Some(n) => format!("x{n}"),
            None => x.split(['.', '#']).next().unwrap_or(x).to_string(),
        }
    }

    fn forall(&mut self, a: &Tm, p: &Tm) -> (String, Tight) {
        if *p == super::term::konst("False") {
            return self.not(a);
        }
        let x = format!("x{}", self.l.len());
        let body = instantiate(p, &c::tree::var(&x));
        if closed(a) && self.logic.is_prop(&self.l, a) {
            let text = self.infix((a, Tight::Or), "==>", (&body, Tight::Implies));
            return (text, Tight::Implies);
        }
        let of = self.term(a);
        self.l.push((x.clone(), prop(self.logic.st, a)));
        let body = self.term(&body);
        self.l.pop();
        (format!("forall |{x}: {of}| {body}"), Tight::Quantifier)
    }

    /// What a condition says: that the comparison it decides holds.
    fn decided(&mut self, t: &Tm) -> Option<(String, Tight)> {
        let (name, _, args) = spine(t)?;
        Some(match (name, args.as_slice()) {
            ("Nat.ble" | "Int.ble", &[a, b]) => self.at_most(a, b),
            ("Int.blt", &[a, b]) => self.compare(a, "<", b),
            ("Nat.beq" | "Int.beq", &[a, b]) => self.compare(a, "===", b),
            ("Bool.not", &[a]) => self.not(a),
            ("Bool.and", &[a, b]) => self.chain(a, "&&", b, Tight::And),
            ("Bool.or", &[a, b]) => self.chain(a, "||", b, Tight::Or),
            _ => return None,
        })
    }

    /// `a <= b`, or `n < b` where `a` is `n + 1`.
    fn at_most(&mut self, a: &Tm, b: &Tm) -> (String, Tight) {
        if let Some(("Nat.succ", _, args)) = spine(a)
            && let &[n] = args.as_slice()
        {
            return self.compare(n, "<", b);
        }
        self.compare(a, "<=", b)
    }

    fn call(&mut self, t: &Tm) -> (String, Tight) {
        if let Some(said) = self.decided(t) {
            return said;
        }
        if let Some((name, _, args)) = spine(t) {
            match (name, args.as_slice()) {
                ("Nat.le" | "Int.le", &[a, b]) => return self.at_most(a, b),
                ("Int.lt" | "Nat.lt", &[a, b]) => return self.compare(a, "<", b),
                ("Or", &[a, b]) => return self.chain(a, "||", b, Tight::Or),
                ("Nat.add" | "Int.add", &[a, b]) => {
                    return self.chain(a, "+", b, Tight::Sum);
                }
                ("Nat.sub" | "Int.sub", &[a, b]) => {
                    return self.chain(a, "-", b, Tight::Sum);
                }
                ("Nat.mul" | "Int.mul", &[a, b]) => {
                    return self.chain(a, "*", b, Tight::Product);
                }
                ("Nat.div", &[a, b]) => {
                    return self.chain(a, "/", b, Tight::Product);
                }
                ("Nat.mod", &[a, b]) => {
                    return self.chain(a, "%", b, Tight::Product);
                }
                ("Nat.succ", &[n]) => {
                    return self.chain(n, "+", &c::tree::nat(1), Tight::Sum);
                }
                ("Int.ofNat", &[n]) => return self.written(n),
                _ => {}
            }
        }
        let (mut args, mut f) = (vec![], t.clone());
        while let Form::Call(g, a) = self.logic.form(&f) {
            args.push(self.term(&a));
            f = g;
        }
        args.reverse();
        let f = self.at(&f, Tight::Whole);
        (format!("{f}({})", args.join(", ")), Tight::Whole)
    }

    fn unlisted(&mut self, t: &Tm) -> (String, Tight) {
        match t {
            Tm::Field { t, f } => {
                return (format!("{}.{f}", self.at(t, Tight::Whole)), Tight::Whole);
            }
            Tm::Model { t, .. } => return self.written(t),
            _ => {}
        }
        if let Some((name, _, args)) = spine(t) {
            // the value of a number of the machine
            if name == "PSigma.fst"
                && let [_, _, x] = args.as_slice()
            {
                return self.written(x);
            }
            if let Some(ty) = name.strip_suffix(".rec")
                && let Some(of) = self.logic.constructors(ty)
                && let Some([on, to @ ..]) = args.get(of.params + 1 + of.each.len()..)
            {
                let text = format!("match {} {{ .. }}", self.term(on));
                if to.is_empty() {
                    return (text, Tight::Quantifier);
                }
                let to: Vec<String> = to.iter().map(|a| self.term(a)).collect();
                return (format!("({text})({})", to.join(", ")), Tight::Whole);
            }
        }
        ("..".into(), Tight::Whole)
    }
}

/// The name of a constant as the program writes it: the last part of its
/// path, with its type where it is a member or a constructor.
fn source_name(name: &str) -> String {
    let parts: Vec<&str> = name
        .split("::")
        .flat_map(|p| p.split('.'))
        .filter(|p| !matches!(*p, "model" | ""))
        .collect();
    let member =
        parts.len() > 1 && parts[parts.len() - 2].starts_with(|c: char| c.is_ascii_uppercase());
    parts[parts.len() - if member { 2 } else { 1 }..].join("::")
}
