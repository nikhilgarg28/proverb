//! Powers of two (`logic.hole`): the library's `pow(2, n)` is the prelude's
//! `pow2(n)`, which the core's shifts state. The search reads the facts and
//! the goal with the one in place of the other, along the equations here.

use super::readings::{Entry, reading};
use super::search::{has_type, prop, prop_of};
use super::term::{
    Along, Tm, any_part, each_of, has_loose, is_app, is_nat, konst, plain_parts, spine, tm,
};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;
use std::rc::Rc;

/// What the propositions read so far say of powers of two.
#[derive(Clone, Default)]
pub(super) struct Powers {
    /// The equations `t === u` found, each `t` once.
    out: Vec<Along>,
    /// The library's fns with a theorem `pow.pow2 : forall n, pow(2, n) =
    /// pow2(n)`.
    pows: Vec<String>,
    /// Whether the prelude's `pow2` is named. Elsewhere `pow(2, n)` meets
    /// nothing stated with `pow2`, and no fn is read through its body.
    pow2: bool,
    /// The fns looked into for a `pow`, while there was none.
    tried: Vec<String>,
    /// The fns that are `pow(2, _)`, and those that name no power.
    aliases: Vec<String>,
    skipped: Vec<String>,
}

/// For each `pow(2, n)` in the goal or the facts of `l`, where `pow` has its
/// theorem, the equation `pow(2, n) === pow2(n)` by it at `n`, and for each
/// call of a fn whose body names one, the equation with that body. The
/// theorem's presence is the kernel's: its instance must check.
pub(super) fn equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[Entry],
    goal: Tm,
) -> Vec<Along> {
    let kept = reading(k, st, l, |read, _| read.powers.last());
    let (at, mut powers) = kept.unwrap_or_default();
    if at < l.len() {
        powers = Rc::new(powers.with(k, st, l, at, None));
        reading(k, st, l, |read, _| {
            read.powers.insert(l.len(), l.len(), powers.clone());
        });
    }
    powers.with(k, st, l, l.len(), Some(goal)).out
}

/// `pow(2, n) === pow2(n)` for `t`, a call `pow(2, n)` of the library's `pow`.
pub(super) fn power(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[Entry],
    t: Tm,
) -> Option<Along> {
    let (pow, n) = power_of_two(st, t)?;
    let pow = pow.to_owned();
    equation(k, st, l, t, n, &pow)
}

impl Powers {
    /// These, which are of the first `at` entries of `l`, with what the
    /// others and `goal` say.
    fn with(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[Entry],
        at: usize,
        goal: Option<Tm>,
    ) -> Powers {
        let mut all = self.clone();
        all.add(k, st, l, &l[at..], goal);
        // A `pow` or `pow2` named for the first time is looked for in the
        // entries before it too.
        if at > 0 && (all.pow2 != self.pow2 || all.pows.len() != self.pows.len()) {
            all = Powers::default();
            all.add(k, st, l, l, goal);
        }
        all
    }

    fn add(
        &mut self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[Entry],
        new: &[Entry],
        goal: Option<Tm>,
    ) {
        let facts = new.iter().filter_map(|(_, t)| prop_of(t));
        let props: Vec<Tm> = goal.into_iter().chain(facts).collect();
        if !self.pow2 {
            let pow2 = konst(st, "pow2");
            let values = new.iter().filter_map(|(_, a)| match a {
                c::LogicalTy::Defined { value, .. } => Some(*value),
                _ => None,
            });
            let mut seen = FxMap::default();
            self.pow2 = (props.iter().copied().chain(values))
                .any(|t| any_part(st, t, &mut seen, &mut |t| t == pow2));
        }
        let applied = match self.pow2 {
            true => applications(st, &props, |_| true),
            false => applications(st, &props, |t| power_of_two(st, t).is_some()),
        };
        for (call, pow, n) in powers_in(st, &applied) {
            if self.out.iter().all(|e| e.t != call)
                && let Some(e) = equation(k, st, l, call, n, &pow)
            {
                self.out.push(e);
                if !self.pows.contains(&pow) {
                    self.pows.push(pow);
                }
            }
        }
        if !self.pow2 {
            return;
        }
        if self.pows.is_empty() {
            self.look_inside(k, st, l, applied.clone());
        }
        if !self.pows.is_empty() {
            self.unfold(k, st, l, applied);
        }
    }

    /// No `pow(2, n)` is written: the library's `pow` is found one or two
    /// layers into a fn that `frontier` applies.
    fn look_inside(
        &mut self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[Entry],
        mut frontier: Vec<Tm>,
    ) {
        for _ in 0..2 {
            let mut next = vec![];
            for t in frontier {
                let Some(g) = plain_head(st, t).map(str::to_owned) else {
                    continue;
                };
                if g == "pow2" || self.tried.contains(&g) {
                    continue;
                }
                let body = k.unfold_head(st, l, &t, &g);
                self.tried.push(g);
                let Some(body) = body else {
                    continue;
                };
                let applied = applications(st, &[body], |_| true);
                for (call, pow, n) in powers_in(st, &applied) {
                    if !self.pows.contains(&pow) && equation(k, st, l, call, n, &pow).is_some() {
                        self.pows.push(pow);
                    }
                }
                for t in applied {
                    if !next.contains(&t) {
                        next.push(t);
                    }
                }
            }
            if !self.pows.is_empty() {
                return;
            }
            frontier = next;
        }
    }

    /// The calls `applied` whose fn names a power, each as its body.
    fn unfold(&mut self, k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[Entry], applied: Vec<Tm>) {
        // A fn whose body names `pow(2, n)` or such an application, one
        // layer (std's `shl(a, n)` is `a * pow2(n)`, its `pow2(n)` is
        // `pow(2, n)`): its application is read through its body, by
        // conversion, so the theorem reaches the `pow` inside.
        let mut cands = applied;
        // Which fn is `pow(2, _)` is read off its body, never found by asking
        // the kernel whether an application converts to one: that would compute
        // `pow2` at whatever numeral some unrelated constant is applied to.
        let as_power = |st: &Store, body: Tm, pows: &[String]| {
            let (pow, n) = power_of_two(st, body)?;
            pows.iter().any(|p| p == pow).then(|| (pow.to_owned(), n))
        };
        let mut i = 0;
        while i < cands.len() {
            let call = cands[i];
            i += 1;
            let Some(g) = plain_head(st, call).map(str::to_owned) else {
                continue;
            };
            if g == "pow2"
                || self.pows.contains(&g)
                || self.skipped.contains(&g)
                || self.out.iter().any(|e| e.t == call)
            {
                continue;
            }
            // the body of the fn applied, one layer
            let Some(body) = k.unfold_head(st, l, &call, &g) else {
                self.skipped.push(g);
                continue;
            };
            // a body that is `pow(2, n)`: the application is `pow2(n)`
            if let Some((pow, n)) = as_power(st, body, &self.pows)
                && let Some(e) = equation(k, st, l, call, n, &pow)
            {
                self.out.push(e);
                if !self.aliases.contains(&g) {
                    self.aliases.push(g);
                }
                continue;
            }
            // a body naming `pow` or an alias
            let mut inner = applications(st, &[body], |_| true);
            let mut names_pow = inner.iter().any(|t| {
                plain_head(st, *t).is_some_and(|h| {
                    self.pows
                        .iter()
                        .chain(&self.aliases)
                        .any(|known| known == h)
                })
            });
            for &t in &inner {
                if names_pow {
                    break;
                }
                if let Some(h) = plain_head(st, t).map(str::to_owned)
                    && h != "pow2"
                    && !self.skipped.contains(&h)
                    && let Some(layer) = k.unfold_head(st, l, &t, &h)
                    && let Some((pow, n)) = as_power(st, layer, &self.pows)
                    && equation(k, st, l, t, n, &pow).is_some()
                {
                    self.aliases.push(h);
                    names_pow = true;
                }
            }
            let equation = names_pow
                .then(|| {
                    ["Nat", "Int"].into_iter().find_map(|ty| {
                        let ty = konst(st, ty);
                        let h = tm!(st, ["Eq.refl" @[1] ty call]);
                        let claim = prop(tm!(st, ["Eq" @[1] ty call body]));
                        has_type(k, st, l, h, &claim).then_some(Along::new(ty, call, body, h))
                    })
                })
                .flatten();
            let Some(e) = equation else {
                self.skipped.push(g);
                continue;
            };
            self.out.push(e);
            // the body's own applications are candidates too
            cands.append(&mut inner);
        }
    }
}

/// The `applied` that are `pow(2, n)`, each with `pow` and `n`.
fn powers_in(st: &Store, applied: &[Tm]) -> Vec<(Tm, String, Tm)> {
    let power = |t: &Tm| power_of_two(st, *t).map(|(pow, n)| (*t, pow.to_owned(), n));
    applied.iter().filter_map(power).collect()
}

/// The head of `t`, where it is a constant at no universe level.
fn plain_head(st: &Store, t: Tm) -> Option<&str> {
    match spine(st, t) {
        Some((name, levels, _)) if levels.is_empty() => Some(name),
        _ => None,
    }
}

/// The closed applications in `ts` whose head is a constant and that are
/// `wanted`, each once.
fn applications(st: &Store, ts: &[Tm], wanted: impl Fn(Tm) -> bool) -> Vec<Tm> {
    let mut out = vec![];
    each_of(st, ts, plain_parts, &mut |t| {
        if is_app(st, t) && wanted(t) && plain_head(st, t).is_some() && !has_loose(st, t) {
            out.push(t);
        }
        false
    });
    out
}

/// `pow` and `n` where `t` is `pow(2, n)`, for a constant `pow`, and `n`
/// names no binder outside it.
fn power_of_two(st: &Store, t: Tm) -> Option<(&str, Tm)> {
    let (pow, args) = mk::spine(st, t);
    let [two, n] = args[..] else {
        return None;
    };
    if !is_nat(st, two, "2") || has_loose(st, n) {
        return None;
    }
    match st.tm_view(pow) {
        View::Const { name, levels } if st.items(levels).is_empty() => Some((st.name(name), n)),
        _ => None,
    }
}

/// `pow(2, n) === pow2(n)` for the term `call` and the library fn `pow`,
/// where its theorem states that.
fn equation(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    call: Tm,
    n: Tm,
    pow: &str,
) -> Option<Along> {
    let ty = konst(st, "Nat");
    let to = tm!(st, ["pow2" n]);
    let lemma = konst(st, &super::pow2_lemma(pow));
    let h = mk::app(st, lemma, n);
    let claim = prop(tm!(st, ["Eq" @[1] ty call to]));
    has_type(k, st, l, h, &claim).then_some(Along::new(ty, call, to, h))
}

#[cfg(test)]
mod tests {
    use super::super::trees::prop;
    use super::*;
    use c::TmTree as T;
    use c::tree::{app, apps, c as konst, eq, lam, nat, pi, var};
    use proverb_core::proof_kernel::Definition;

    /// The prelude with a `pow` that has its theorem, `scaled(a, n)`, which
    /// is `a * pow(2, n)`, and `next(n)`, which names no power.
    fn program() -> c::Program {
        let nats = || konst("Nat", &[]);
        let of = |f: &str, xs: Vec<T>| apps(konst(f, &[]), xs);
        let b = |i| T::Bound { i };
        let power = |n: T| of("pow", vec![nat(2), n]);
        let two = || pi(nats(), pi(nats(), nats()));
        let theorem = pi(nats(), eq(nats(), power(b(0)), of("pow2", vec![b(0)])));
        let refl = apps(konst("Eq.refl", &[1]), [nats(), of("pow2", vec![b(0)])]);
        let shl = of("Nat.mul", vec![b(1), power(b(0))]);
        let mut program = c::prelude().clone();
        for (name, ty, value) in [
            ("pow", two(), lam(nats(), konst("pow2", &[]))),
            ("pow.pow2", theorem, lam(nats(), refl)),
            ("scaled", two(), lam(nats(), lam(nats(), shl))),
            ("next", pi(nats(), nats()), konst("Nat.succ", &[])),
        ] {
            let lower = |t: &T| c::tree::lower_closed(t).expect("a closed term");
            program.definitions.push(Definition {
                level_params: 0,
                name: name.into(),
                r#type: lower(&ty),
                value: lower(&value),
                opaque_body: false,
            });
        }
        program
    }

    /// The equations of a scope and a goal do not depend on which scopes were
    /// read before: the first name of `pow` or `pow2` may come last.
    #[test]
    fn powers_are_read_as_if_the_scope_were_the_first() {
        let program = program();
        let st = &mut c::new_store();
        let kept = c::kernel::Kernel::new(st, &program);
        assert!(
            kept.admission_error().is_none(),
            "{:?}",
            kept.admission_error()
        );
        let of = |f: &str, xs: Vec<T>| apps(konst(f, &[]), xs);
        let shift = |n: &str| of("scaled", vec![var("x"), var(n)]);
        let is = |a: T, b: T| eq(konst("Nat", &[]), a, b);
        let mut entry = |x: &str, a: T| (x.to_owned(), prop(st, &a));
        let [x, y] = ["x", "y"].map(|x| entry(x, konst("Nat", &[])));
        let shifted = entry("s", is(shift("y"), var("x")));
        let written = entry("w", is(of("pow", vec![nat(2), var("x")]), var("y")));
        let prelude = entry("p", is(app(konst("pow2", &[]), var("y")), var("x")));
        let other = entry("o", is(of("next", vec![var("x")]), var("y")));
        let scopes = [
            (vec![&x, &y, &other], [0, 0]),
            (vec![&x, &y, &shifted], [0, 0]),
            (vec![&x, &y, &shifted, &prelude], [1, 2]),
            (vec![&x, &y, &shifted, &other], [0, 0]),
            (vec![&x, &y, &shifted, &other, &written], [1, 1]),
            (vec![&x, &y, &shifted, &other, &written, &prelude], [2, 3]),
            (vec![&x, &y, &prelude, &other], [0, 1]),
            (vec![&x, &y, &prelude, &other, &shifted], [1, 2]),
        ];
        let goals = [var("x"), shift("x")].map(|left| c::tree::id(st, &is(left, var("y"))));
        for (l, counts) in scopes {
            let l: Vec<Entry> = l.into_iter().cloned().collect();
            for (goal, count) in goals.into_iter().zip(counts) {
                let new = c::kernel::Kernel::new(st, &program);
                let sides = |found: Vec<Along>| {
                    let mut sides: Vec<_> = found.iter().map(|e| (e.t, e.v)).collect();
                    sides.sort();
                    sides
                };
                let found = sides(equations(&kept, st, &l, goal));
                assert_eq!(found, sides(equations(&new, st, &l, goal)));
                assert_eq!(found.len(), count);
            }
        }
    }
}
