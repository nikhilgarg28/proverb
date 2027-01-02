//! Terms in the words of the program, for the goal that a strategy was left
//! with. A form with no short spelling is `..`, and a value that the program
//! does not name is `_`.

use num_bigint::BigUint;
use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::is_model_fn_name;
use proverb_core::chapter13::snaps::{eliminates, field_names, owner};
use proverb_core::chapter13::terms::{ShapeId, ShapeView, Terms, Tms, View, instantiate, mk};
use proverb_store::terms::Sym;

use super::super::decisions;
use super::super::search::prop;
use super::super::term::{Tm, args_of, bool_value, is_const, spine};
use super::term::{Context, Form, Logic, closed};

/// How tightly the operators of a term bind, the loosest first.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Tight {
    Quantifier,
    Implies,
    Or,
    And,
    Compare,
    BitOr,
    BitXor,
    BitAnd,
    Shift,
    Sum,
    Product,
    Not,
    Whole,
}

/// How many parts of one term are written before the rest is `..`.
const PARTS: usize = 200;

pub(super) struct Show<'s, 'a, 'p> {
    logic: &'s mut Logic<'a, 'p>,
    l: Context,
    names: &'s [(String, String)],
    /// How many more parts of the term are written.
    parts: usize,
    /// Whether the term has a local that the program names.
    named: bool,
    /// Whether something in the term is not written.
    cut: bool,
}

/// What the program calls the local `x`, if it names it. `names` are those
/// of the locals that are named otherwise here.
pub(super) fn local_name(names: &[(String, String)], x: &str) -> Option<String> {
    if let Some((_, name)) = names.iter().find(|(y, _)| y == x) {
        return Some(name.clone());
    }
    // a value that a step introduced
    if let Some(n) = x.strip_prefix(super::NEW) {
        return Some(format!("x{n}"));
    }
    // elaboration and the checker name values of their own
    if x.starts_with(['$', '%']) || x.contains("::") {
        return None;
    }
    x.split(['.', '#']).next().map(str::to_string)
}

impl<'s, 'a, 'p> Show<'s, 'a, 'p> {
    pub fn new(logic: &'s mut Logic<'a, 'p>, l: Context, names: &'s [(String, String)]) -> Self {
        Self {
            logic,
            l,
            names,
            parts: 0,
            named: false,
            cut: false,
        }
    }

    pub fn goal(&mut self, t: Tm) -> String {
        (self.parts, self.named, self.cut) = (PARTS, false, false);
        let t = self.logic.named(&self.l, t);
        self.term(t)
    }

    /// `t`, unless it would tell nothing: something in it is not written,
    /// and nothing in it is a value that the program names.
    pub fn fact(&mut self, t: Tm) -> Option<String> {
        let text = self.goal(t);
        (self.named || !self.cut).then_some(text)
    }

    /// `t`, if all of it is written.
    pub fn whole(&mut self, t: Tm) -> Option<String> {
        let text = self.goal(t);
        (!self.cut).then_some(text)
    }

    fn term(&mut self, t: Tm) -> String {
        self.at(t, Tight::Quantifier)
    }

    /// `t`, or what it stands for where it is a value that the program does
    /// not name.
    fn meant(&mut self, mut t: Tm) -> Tm {
        while let Some(x) = mk::as_var(self.logic.st, t)
            && local_name(self.names, x).is_none()
            && let Some((_, c::LogicalTy::Defined { value, .. })) =
                self.l.iter().rev().find(|(y, _)| y == x)
        {
            t = self.logic.settle(*value);
        }
        t
    }

    /// `t` as an operand of an operator that binds as tightly as `least`.
    fn at(&mut self, t: Tm, least: Tight) -> String {
        let (text, tight) = self.written(t);
        if tight < least {
            format!("({text})")
        } else {
            text
        }
    }

    /// `a op b`, whose operands bind at least as tightly as these.
    fn infix(&mut self, (a, left): (Tm, Tight), op: &str, (b, right): (Tm, Tight)) -> String {
        let (a, b) = (self.at(a, left), self.at(b, right));
        format!("{a} {op} {b}")
    }

    /// `a op b op c` is `(a op b) op c`.
    fn chain(&mut self, a: Tm, op: &str, b: Tm, tight: Tight) -> (String, Tight) {
        let next = match tight {
            Tight::Or | Tight::And => tight,
            Tight::BitOr | Tight::BitXor | Tight::BitAnd => tight,
            Tight::Shift => Tight::Sum,
            Tight::Sum => Tight::Product,
            _ => Tight::Not,
        };
        (self.infix((a, tight), op, (b, next)), tight)
    }

    fn compare(&mut self, a: Tm, op: &str, b: Tm) -> (String, Tight) {
        let text = self.infix((a, Tight::BitOr), op, (b, Tight::BitOr));
        (text, Tight::Compare)
    }

    fn not(&mut self, p: Tm) -> (String, Tight) {
        (format!("!{}", self.at(p, Tight::Whole)), Tight::Not)
    }

    /// What stands for a term that is not written.
    fn unwritten(&mut self) -> (String, Tight) {
        self.cut = true;
        ("..".into(), Tight::Whole)
    }

    fn written(&mut self, t: Tm) -> (String, Tight) {
        let whole = |text: String| (text, Tight::Whole);
        let Some(parts) = self.parts.checked_sub(1) else {
            return self.unwritten();
        };
        self.parts = parts;
        let t = self.meant(t);
        match self.logic.form(t) {
            Form::Local(x) => {
                let x = self.logic.st.name(x).to_string();
                whole(self.local(&x))
            }
            Form::Bound(_) => whole("_".into()),
            Form::Number(n) => whole(self.logic.st.digits(n).into_owned()),
            Form::Name(t) => match (bool_value(self.logic.st, t), spine(self.logic.st, t)) {
                (Some(value), _) => whole(value.to_string()),
                (_, Some((name, _, args))) => {
                    let name = name.to_string();
                    let part = self.snapshot(&name, &args);
                    part.unwrap_or_else(|| whole(source_name(&name)))
                }
                _ => self.unwritten(),
            },
            // a condition that holds is what it decides
            Form::Same(a, b) => {
                let (a, b) = (self.meant(a), self.meant(b));
                let [left, right] = [a, b].map(|t| bool_value(self.logic.st, t));
                match (self.decided(a), right) {
                    (None, Some(true)) if left.is_some() => self.written(a),
                    (Some(said), Some(true)) => said,
                    (Some(_), Some(false)) => self.not(a),
                    _ => self.compare(a, "===", b),
                }
            }
            Form::If(c, a, b) => {
                let (c, a, b) = (self.term(c), self.term(a), self.term(b));
                (
                    format!("if {c} {{ {a} }} else {{ {b} }}"),
                    Tight::Quantifier,
                )
            }
            Form::Both(p, q) => self.chain(p, "&&", q, Tight::And),
            Form::Forall(a, p) => self.forall(a, p),
            Form::Call(..) => self.call(t),
            Form::Unlisted => self.unlisted(t),
        }
    }

    fn local(&mut self, x: &str) -> String {
        match local_name(self.names, x) {
            Some(name) => {
                self.named = true;
                name
            }
            None => {
                self.cut = true;
                "_".into()
            }
        }
    }

    fn forall(&mut self, a: Tm, p: Tm) -> (String, Tight) {
        if is_const(self.logic.st, p, "False") {
            return self.not(a);
        }
        let x = format!("x{}", self.l.len());
        let var = mk::var(self.logic.st, &x);
        let body = instantiate(self.logic.st, p, var);
        if closed(self.logic.st, a) && self.logic.is_prop(&self.l, a) {
            let text = self.infix((a, Tight::Or), "==>", (body, Tight::Implies));
            return (text, Tight::Implies);
        }
        let of = self.term(a);
        self.l.push((x.clone(), prop(a)));
        let body = self.term(body);
        self.l.pop();
        (format!("forall |{x}: {of}| {body}"), Tight::Quantifier)
    }

    /// What a condition says: that the comparison it decides holds.
    fn decided(&mut self, t: Tm) -> Option<(String, Tight)> {
        let (name, _, args) = spine(self.logic.st, t)?;
        Some(match (name, args.as_slice()) {
            ("Nat.ble" | "Int.ble", &[a, b]) => self.at_most(a, b),
            ("Int.blt", &[a, b]) => self.compare(a, "<", b),
            ("Nat.beq" | "Int.beq", &[a, b]) => self.compare(a, "===", b),
            ("Bool.not", &[a]) => self.not(a),
            ("Bool.and", &[a, b]) => self.chain(a, "&&", b, Tight::And),
            ("Bool.or", &[a, b]) => self.chain(a, "||", b, Tight::Or),
            // any other `decide!` is its proposition
            _ => {
                let Logic { k, st, .. } = &mut *self.logic;
                let decision = decisions::to_prove(k, st, t, true)?;
                self.written(decision.prop)
            }
        })
    }

    /// `a <= b`, or `n < b` where `a` is `n + 1`.
    fn at_most(&mut self, a: Tm, b: Tm) -> (String, Tight) {
        if let Some([n]) = args_of(self.logic.st, a, "Nat.succ") {
            return self.compare(n, "<", b);
        }
        self.compare(a, "<=", b)
    }

    fn call(&mut self, t: Tm) -> (String, Tight) {
        if let Some(said) = self.decided(t) {
            return said;
        }
        if let Some((name, _, args)) = spine(self.logic.st, t) {
            if let (Some((op, tight)), &[a, b]) = (operator(name), args.as_slice()) {
                return self.chain(a, op, b, tight);
            }
            if owner(name).is_some() {
                let name = name.to_string();
                if let Some(said) = self.snapshot(&name, &args) {
                    return said;
                }
                return self.unwritten();
            }
            match (name, args.as_slice()) {
                ("Nat.le" | "Int.le", &[a, b]) => return self.at_most(a, b),
                ("Int.lt" | "Nat.lt", &[a, b]) => return self.compare(a, "<", b),
                ("Or", &[a, b]) => return self.chain(a, "||", b, Tight::Or),
                ("Nat.succ", &[n]) => {
                    let one = mk::nat(self.logic.st, 1);
                    return self.chain(n, "+", one, Tight::Sum);
                }
                ("Int.neg", &[a]) => {
                    return (format!("-{}", self.at(a, Tight::Whole)), Tight::Not);
                }
                // `-3` is `Int.negSucc 2`
                ("Int.negSucc", &[n]) => {
                    let literal = match self.logic.form(n) {
                        Form::Number(n) => self.logic.st.digits(n).parse::<BigUint>().ok(),
                        _ => None,
                    };
                    let less = match literal {
                        Some(n) => (n + 1u32).to_string(),
                        None => format!("({} + 1)", self.at(n, Tight::Sum)),
                    };
                    return (format!("-{less}"), Tight::Not);
                }
                ("Int.lnot", &[a]) => return self.not(a),
                ("Int.fdivNat", &[a, b]) => {
                    if let Some([n]) = args_of(self.logic.st, b, "pow2") {
                        return self.chain(a, ">>", n, Tight::Shift);
                    }
                }
                // a number is written the same way as either type
                ("Int.ofNat", &[n]) | ("Int.toNat", &[n, _]) => return self.written(n),
                // An array after a write can reach the goal as its update
                // history alone, with no binding for the current value.
                ("List.modify", &[_, _, _, _]) | ("List.replicate", &[_, _, _]) => {
                    self.cut = true;
                    return ("_".into(), Tight::Whole);
                }
                ("List.get", &[_, list, i, _]) => {
                    let (list, i) = (self.at(list, Tight::Whole), self.term(i));
                    return (format!("{list}[{i}]"), Tight::Whole);
                }
                _ => {}
            }
        }
        // the model of a value of a type parameter is written as the value
        if let Form::Call(f, a) = self.logic.form(t)
            && mk::as_var(self.logic.st, f).is_some_and(is_model_fn_name)
        {
            return self.written(a);
        }
        let (mut args, mut f) = (vec![], t);
        while let Form::Call(g, a) = self.logic.form(f) {
            // what a bound or a type parameter stands for is not written
            // in a call
            let of_type = mk::as_var(self.logic.st, a).is_some_and(|x| x.contains("::"));
            // which proof it is does not matter
            if self.logic.ends_in_proof(f) {
                args.push("_".into());
            } else if !of_type {
                args.push(self.term(a));
            }
            f = g;
        }
        args.reverse();
        let f = self.at(f, Tight::Whole);
        (format!("{f}({})", args.join(", ")), Tight::Whole)
    }

    fn unlisted(&mut self, t: Tm) -> (String, Tight) {
        match self.logic.st.tm_view(t) {
            View::Field { t, f } => {
                let t = self.at(t, Tight::Whole);
                let text = format!("{t}.{}", self.logic.st.name(f));
                return (text, Tight::Whole);
            }
            // the `let` that a field of a call is read through
            View::LetE { value, body, .. } => {
                let t = instantiate(self.logic.st, body, value);
                return self.written(t);
            }
            View::Model { t, .. } => return self.written(t),
            View::Record { s, values } => return self.record(s, values),
            View::Cases { s, t, arms, .. } => {
                if let Some(pattern) = self.variant_pattern(s, arms) {
                    return (
                        format!("matches!({}, {pattern})", self.term(t)),
                        Tight::Whole,
                    );
                }
                self.cut = true;
                return (
                    format!("match {} {{ .. }}", self.term(t)),
                    Tight::Quantifier,
                );
            }
            _ => {}
        }
        // a number of the machine is its value and that it fits
        let st = &*self.logic.st;
        let number = spine(st, t).and_then(|(name, levels, args)| {
            let is = matches!(name, "PSigma.fst" | "PSigma.mk") && levels == [1, 0];
            args.get(2).copied().filter(|_| is)
        });
        if let Some(x) = number {
            return self.written(x);
        }
        let (of, args) = mk::spine(st, t);
        if !args.is_empty() && matches!(st.tm_view(of), View::Field { .. }) {
            let of = self.term(of);
            let args: Vec<String> = args.iter().map(|a| self.term(*a)).collect();
            return (format!("({of})({})", args.join(", ")), Tight::Whole);
        }
        if !args.is_empty()
            && let View::Const { name, .. } = st.tm_view(of)
            && eliminates(st.name(name)).is_some()
            && let Some(of) = self.logic.constructors(name)
            && let Some([on, to @ ..]) = args.get(of.params + 1 + of.each.len()..)
        {
            let text = format!("match {} {{ .. }}", self.term(*on));
            self.cut = true;
            if to.is_empty() {
                return (text, Tight::Quantifier);
            }
            let to: Vec<String> = to.iter().map(|a| self.term(*a)).collect();
            return (format!("({text})({})", to.join(", ")), Tight::Whole);
        }
        self.unwritten()
    }

    /// A snapshot pattern test has one true arm and all other arms false.
    /// A guard using the payload is not a wildcard pattern.
    fn variant_pattern(&self, s: ShapeId, arms: Tms) -> Option<String> {
        let st = &*self.logic.st;
        let ShapeView::Named { name, .. } = st.shape_view(s) else {
            return None;
        };
        let decl = self.logic.k.types().snap(st.name(name))?;
        let arms = st.tms_items(arms);
        if decl.is_struct || decl.variants.len() != arms.len() {
            return None;
        }
        let mut found = None;
        for (i, mut arm) in arms.into_iter().enumerate() {
            let arity = decl.fields_at(st, i).len();
            for _ in 0..arity {
                let View::Lam { body, .. } = st.tm_view(arm) else {
                    return None;
                };
                arm = body;
            }
            if is_const(st, arm, "False") {
                continue;
            }
            if found.is_some() || !is_const(st, arm, "True") {
                return None;
            }
            let mut pattern = format!("{}::{}", source_name(&decl.name), decl.variants[i].0);
            if arity != 0 {
                pattern.push_str(&format!("({})", vec!["_"; arity].join(", ")));
            }
            found = Some(pattern);
        }
        found
    }

    /// A struct or a tuple that is written out.
    fn record(&mut self, s: ShapeId, values: Tms) -> (String, Tight) {
        let st = &*self.logic.st;
        let name = match st.shape_view(s) {
            ShapeView::Record { name, .. } | ShapeView::Named { name, .. } => name,
            _ => return self.unwritten(),
        };
        let Some(fields) = field_names(self.logic.k.snaps(), st, s) else {
            return self.unwritten();
        };
        let (name, values) = (source_name(st.name(name)), st.tms_items(values));
        self.fields(name, &fields, &values)
    }

    fn fields(&mut self, name: String, fields: &[Sym], values: &[Tm]) -> (String, Tight) {
        let is_tuple = name == "()";
        let mut parts = vec![];
        for (value, f) in values.iter().zip(fields) {
            let value = self.term(*value);
            parts.push(match self.logic.st.name(*f) {
                _ if is_tuple => value,
                f if f == value => value,
                f => format!("{f}: {value}"),
            });
        }
        let parts = parts.join(", ");
        let text = match is_tuple {
            true if fields.len() == 1 => format!("({parts},)"),
            true => format!("({parts})"),
            false => format!("{name} {{ {parts} }}"),
        };
        (text, Tight::Whole)
    }

    /// A value, a field or a `match` as the kernel has it for the snapshot
    /// type of a struct, enum or union: its constant `name` at `args`.
    fn snapshot(&mut self, name: &str, args: &[Tm]) -> Option<(String, Tight)> {
        let d = self.logic.k.types().snap(owner(name)?)?;
        let args = args.get(d.params.len()..)?;
        if let Some(i) = d.read_by(self.logic.st, name) {
            let &[of] = args else { return None };
            let f = d.fields_at(self.logic.st, 0)[i];
            let of = self.at(of, Tight::Whole);
            return Some((format!("{of}.{}", self.logic.st.name(f)), Tight::Whole));
        }
        if d.cases_by(name) {
            let of = self.term(*args.get(1 + d.variants.len())?);
            self.cut = true;
            return Some((format!("match {of} {{ .. }}"), Tight::Quantifier));
        }
        let at = (d.variants.iter()).position(|(v, _)| d.ctor(v) == name)?;
        let fields = d.fields_at(self.logic.st, at);
        if args.len() != fields.len() {
            return None;
        }
        let of = source_name(&d.name);
        if d.is_struct {
            return Some(self.fields(of, &fields, args));
        }
        let of = format!("{of}::{}", d.variants[at].0);
        let args: Vec<String> = args.iter().map(|a| self.term(*a)).collect();
        let text = match args.is_empty() {
            true => of,
            false => format!("{of}({})", args.join(", ")),
        };
        Some((text, Tight::Whole))
    }
}

/// The operator that the definition `name` of the prelude is written as.
fn operator(name: &str) -> Option<(&'static str, Tight)> {
    Some(match name {
        "Nat.add" | "Int.add" => ("+", Tight::Sum),
        // `Int.subNatNat` is `-` of two `Nat`s
        "Nat.sub" | "Int.sub" | "Int.subNatNat" => ("-", Tight::Sum),
        "Nat.mul" | "Int.mul" => ("*", Tight::Product),
        "Nat.div" | "Int.tdiv" => ("/", Tight::Product),
        "Nat.mod" | "Int.tmod" => ("%", Tight::Product),
        "Nat.land" | "Int.land" => ("&", Tight::BitAnd),
        "Nat.lor" | "Int.lor" => ("|", Tight::BitOr),
        "Nat.xor" | "Int.xor" => ("^", Tight::BitXor),
        _ => return None,
    })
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
