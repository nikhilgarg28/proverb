//! Evidence for the validity steps of transmute.proof. Keep the byte
//! operations opaque. The only reduction here is selecting a member
//! of a dictionary; neither its definition nor a byte is inspected.
use super::super::term::{abstract_term, beta_head, each, eq_parts, plain_parts, rewrite_term};
use super::{
    Along, Known, Relations, Store, Terms, Tm, TmIds, View, c, fields, head_const, konst, mk, pi,
    project, spine,
};

pub(super) const INTO: &str = "foundation::mem::IntoBytes.interface";
pub(super) const FROM: &str = "foundation::mem::FromBytes.interface";
pub(super) const TRY: &str = "foundation::mem::TryFromBytes.interface";
const PART: &str = "foundation::mem::part";

/// Byte dictionaries have a dependent telescope. Use the parameter
/// boundary of the declared constructor, so that adding a law after
/// `valid` cannot silently select `reads` instead. Ignore partial or
/// over-applied constructors. The proof kernel checks every use.
fn literal(st: &Store, program: &c::Program, dict: Tm, interface: &str) -> Option<(TmIds, TmIds)> {
    let (name, _, args) = spine(st, dict)?;
    if name.strip_suffix(".mk") != Some(interface) {
        return None;
    }
    let class = c::lookup::declared(&program.inductives, interface)?;
    let [ctor] = class.ctors.as_slice() else {
        return None;
    };
    if ctor.name != name {
        return None;
    }
    let mut tail = &*ctor.r#type;
    let mut arity = 0;
    while let proverb_core::proof_kernel::Term::Pi { body, .. } = tail {
        arity += 1;
        tail = body;
    }
    if arity != args.len() {
        return None;
    }
    let (params, fields) = args.split_at_checked(class.params as usize)?;
    if fields.is_empty() {
        return None;
    }
    Some((TmIds::from_slice(params), TmIds::from_slice(fields)))
}

/// The implementation of FromBytes supplies the law for its *super*
/// dictionary's valid. In particular, no name is derived from a type's
/// spelling or the order in which implementations were seen.
pub(super) fn record(
    st: &Store,
    program: &c::Program,
    out: &mut Relations,
    interface: &str,
    w: Tm,
) {
    let Some((params, fs)) = literal(st, program, w, interface) else {
        return;
    };
    if interface == TRY {
        if let Some((name, _, args)) = spine(st, fs[0]) {
            out.entry(name.to_owned()).or_default().generics = args.len();
        }
        return;
    }
    let (op, law, member) = match (interface, &params[..], &fs[..]) {
        (INTO, _, [bytes, count, ..]) => (*bytes, *count, "bytes_count"),
        (FROM, [.., reader], [any]) => {
            let Some((_, fields)) = literal(st, program, *reader, TRY) else {
                return;
            };
            (fields[0], *any, "any")
        }
        _ => return,
    };
    let (Some((name, _, args)), Some(law)) = (spine(st, op), head_const(st, law)) else {
        return;
    };
    let entry = out.entry(name.to_owned()).or_default();
    entry.generics = args.len();
    if !entry.laws.iter().any(|(k, _)| *k == member) {
        entry.laws.push((member, law.to_owned()));
    }
}

/// A call to a byte operation, with its last argument removed. For a
/// projection retain the actual dictionary, including a bound in scope.
enum Operation {
    Named(String, TmIds),
    Projected(TmIds, Tm),
}

impl Operation {
    fn read(known: &Known<'_, '_>, st: &mut Store, t: Tm, interface: &str) -> Option<(Self, Tm)> {
        let (name, _, args) = spine(st, t)?;
        let (&x, rest) = args.split_last()?;
        if name.strip_suffix(".rec") == Some(interface) {
            let (&dict, prefix) = rest.split_last()?;
            let (params, projection) = prefix.split_at(prefix.len().checked_sub(2)?);
            // valid and bytes are the first fields. Count the binders
            // in the minor premise, including the implementation's laws.
            let mut body = projection[1];
            let mut count = 0;
            while let View::Lam { body: inner, .. } = st.tm_view(body) {
                body = inner;
                count += 1;
            }
            if !matches!(st.tm_view(body), View::Bound { i } if count > 0 && i == count - 1) {
                return None;
            }
            let actual = known.k.whnf(st, known.l, &dict).unwrap_or(dict);
            if let Some((_, fs)) = literal(st, known.k.program(), actual, interface) {
                let (name, _, params) = spine(st, fs[0])?;
                return Some((Self::Named(name.to_owned(), params), x));
            }
            return Some((Self::Projected(TmIds::from_slice(params), dict), x));
        }
        let rule = known.all.get(name)?;
        (rule.generics == rest.len())
            .then(|| (Self::Named(name.to_owned(), TmIds::from_slice(rest)), x))
    }

    fn law(&self, known: &Known<'_, '_>, st: &mut Store, member: &str) -> Option<Tm> {
        self.law_at(known, st, member, super::DEPTH)
    }

    fn law_at(
        &self,
        known: &Known<'_, '_>,
        st: &mut Store,
        member: &str,
        depth: u32,
    ) -> Option<Tm> {
        match self {
            Self::Projected(params, dict) if member == "bytes_count" => {
                let fs = fields(known.k, st, known.l, INTO, params)?;
                (fs.len() >= 2).then(|| project(st, INTO, params, &fs, 1, *dict))
            }
            Self::Projected(_, dict) if member == "any" => {
                // A logic binder is in the local context. A runtime
                // function's type bounds precede it in the kernel.
                let scope = known.k.scope_context(st);
                for (x, a) in known.l.iter().rev().chain(scope.iter()) {
                    let Some(params) = from_bound(st, a) else {
                        continue;
                    };
                    if params.last() != Some(dict) {
                        continue;
                    }
                    let fs = fields(known.k, st, known.l, FROM, &params)?;
                    let from = mk::var(st, x);
                    return (fs.len() == 1).then(|| project(st, FROM, &params, &fs, 0, from));
                }
                None
            }
            Self::Projected(..) => None,
            Self::Named(name, params) => {
                let (_, law) = known
                    .all
                    .get(name)?
                    .laws
                    .iter()
                    .find(|(m, _)| *m == member)?;
                let f = konst(st, law);
                let mut call = mk::apps(st, f, params.iter().copied());
                // An array's any takes one more dictionary than its
                // valid. Fill extra bounds only with checked evidence.
                let (mut ty, _) = known.k.type_of(st, known.l, &call)?;
                while let Some((domain, body)) = pi(st, ty) {
                    if head_const(st, domain) != Some(FROM) {
                        break;
                    }
                    let evidence = known.evidence(st, domain, depth.checked_sub(1)?)?;
                    call = mk::app(st, call, evidence);
                    ty = super::instantiate(st, body, evidence);
                }
                Some(call)
            }
        }
    }
}

// A dictionary's type in Core's scope can be the application of
// the trait's type family to its parameters. Expose that head without
// unfolding the dictionary itself, or the definition of any operation.
fn from_bound(st: &mut Store, a: &c::LogicalTy) -> Option<TmIds> {
    let ty = beta_head(st, super::prop_of(a)?);
    let (FROM, _, params) = spine(st, ty)? else {
        return None;
    };
    Some(params)
}

/// An implementation for an array or a slice needs the FromBytes
/// dictionary for its element. Recover it from the actual TryFromBytes
/// witness and the implementation supplying its law. E.g. reading
/// [[u8; 2]; 4] makes two such steps and reading [bool; 2] gets stuck.
pub(super) fn from_evidence(
    known: &Known<'_, '_>,
    st: &mut Store,
    params: TmIds,
    depth: u32,
) -> Option<Tm> {
    let scope = known.k.scope_context(st);
    for (x, a) in scope.iter() {
        if let Some(actual) = from_bound(st, a)
            && actual == params
        {
            return Some(mk::var(st, x));
        }
    }
    let reader = *params.last()?;
    let dict = known.k.whnf(st, known.l, &reader).unwrap_or(reader);
    let (_, members) = literal(st, known.k.program(), dict, TRY)?;
    let (valid, _, args) = spine(st, members[0])?;
    let target = Operation::Named(valid.to_owned(), args);
    let any = target.law_at(known, st, "any", depth)?;
    let ctor = konst(st, &format!("{FROM}.mk"));
    Some(mk::apps(st, ctor, params.into_iter().chain([any])))
}

/// The equation for the length of the source, applied once to a
/// premise mentioning that length. The other side is the one goal.
fn at_size(known: &Known<'_, '_>, st: &mut Store, eq: Along, premise: Tm) -> Option<(Tm, Tm)> {
    let premise = beta_head(st, premise);
    // The premise can spell a snapshot by its shape or its expanded
    // type, and bytes by a dictionary projection or the selected method.
    // Abstract the length exactly as the premise spells it, after the
    // kernel confirms it is the left side of the count equation.
    let name = head_const(st, eq.t)?;
    let mut lengths = vec![];
    each(st, premise, plain_parts, &mut |t| {
        if head_const(st, t) == Some(name) {
            lengths.push(t);
            return true;
        }
        false
    });
    let len = lengths
        .into_iter()
        .find(|t| *t == eq.t || known.k.same(st, known.l, t, &eq.t))?;
    let body = abstract_term(st, premise, len, 1)?;
    Some((body, rewrite_term(st, premise, len, eq.v)?))
}

pub(crate) fn validity(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
) -> Option<Tm> {
    let goal = beta_head(st, goal);
    // An owner can establish the size bound from its allocation. Its
    // caller supplies just the implication from fits to valid. In that
    // case the partially applied FromBytes law is the entire proof.
    let implication = pi(st, goal);
    let conclusion = implication.map_or(goal, |(_, body)| body);
    let name = head_const(st, conclusion)?;
    if !(name.ends_with("::valid") || name.strip_suffix(".rec") == Some(TRY)) {
        return None;
    }
    let all = k.relations(|p| super::relations(st, p, []));
    let known = Known { k, l, all: &all };
    if implication.is_some() {
        // The conclusion must be independent of the proof of fits.
        // Check the complete domain too, so a weaker premise cannot
        // certify invalid or out-of-range input.
        let body = super::unshift(st, conclusion, 1)?;
        let (target, input) = Operation::read(&known, st, body, TRY)?;
        let law = target.law(&known, st, "any")?;
        let proof = mk::app(st, law, input);
        let (ty, _) = k.type_of(st, l, &proof)?;
        return k.same(st, l, &ty, &goal).then_some(proof);
    }
    let (target, input) = Operation::read(&known, st, goal, TRY)?;
    let part = spine(st, input).and_then(|(s, _, a)| match (s, &a[..]) {
        (PART, [bytes, i, n]) => Some((*bytes, *i, *n)),
        _ => None,
    });
    let source = part.map_or(input, |(b, _, _)| b);
    // A common range has a length even when the union has no writer
    // (its padding and possible pointers preclude one). Use the checked
    // length lemma only for an unrestricted reader of that exact width.
    if let Some(("foundation::mem::common_bytes", _, args)) = spine(st, input) {
        let any = target.law(&known, st, "any")?;
        let count = konst(st, "foundation::mem::common_count");
        let length = mk::apps(st, count, args);
        let proof = mk::apps(st, any, [input, length]);
        let (ty, _) = k.type_of(st, l, &proof)?;
        return k.same(st, l, &ty, &goal).then_some(proof);
    }
    let (writer, x) = Operation::read(&known, st, source, INTO)?;
    let prove = |st: &mut Store, p| super::super::search::derive_t(k, st, l, p);
    let Some(any) = target.law(&known, st, "any") else {
        // The concrete scalar law states its precise source and target.
        // Check its conclusion before asking the solver about the number.
        if part.is_none() && matches!(target, Operation::Named(..)) {
            let numeric = target.law(&known, st, "valid_tag");
            let scalar = ["foundation::mem::valid_bool", "foundation::mem::valid_char"]
                .map(|n| konst(st, n));
            for rule in numeric.into_iter().chain(scalar) {
                let call = mk::app(st, rule, x);
                let Some((ty, _)) = k.type_of(st, l, &call) else {
                    continue;
                };
                let (premises, result) = super::pis(st, ty);
                let Some(result) = super::unshift(st, result, premises.len() as u32) else {
                    continue;
                };
                if !k.same(st, l, &result, &goal) {
                    continue;
                }
                let mut proof = call;
                for (i, &premise) in premises.iter().enumerate() {
                    let condition = super::unshift(st, premise, i as u32)?;
                    let evidence = if head_const(st, condition).is_some_and(|name| {
                        name.ends_with("::valid") || name.strip_suffix(".rec") == Some(TRY)
                    }) {
                        let (_, bytes) = Operation::read(&known, st, condition, TRY)?;
                        // A payload of zero bytes still needs FromBytes.
                        // The field premise is about a part, so it can
                        // only use the size rule, never a numeric law.
                        if head_const(st, bytes) != Some(PART) {
                            return None;
                        }
                        validity(k, st, l, condition)?
                    } else {
                        // Only the final numeric premise uses proof search.
                        if i + 1 != premises.len() {
                            return None;
                        }
                        super::super::search::solve(
                            k,
                            st,
                            l,
                            &super::super::search::prop(condition),
                        )?
                    };
                    proof = mk::app(st, proof, evidence);
                }
                return Some(proof);
            }
        }
        return None;
    };
    let count = writer.law(&known, st, "bytes_count")?;
    let count = mk::app(st, count, x);
    let (ty, _) = k.type_of(st, l, &count)?;
    let [nat, len, size] = eq_parts(st, ty)?;
    let size = beta_head(st, size);
    let mut eq = Along::new(nat, len, size, count);
    if let Some((bytes, i, n)) = part {
        let part_size = konst(st, "foundation::mem::part_size");
        let law = mk::apps(st, part_size, [bytes, i, n]);
        let (ty, _) = k.type_of(st, l, &law)?;
        let (premise, _) = pi(st, ty)?;
        let (body, at) = at_size(&known, st, eq, premise)?;
        let ok = prove(st, at)?;
        let bound = eq.transport(st, body, ok);
        let proof = mk::app(st, law, bound);
        let (ty, _) = k.type_of(st, l, &proof)?;
        let [nat, len, width] = eq_parts(st, ty)?;
        eq = Along::new(nat, len, width, proof);
    }
    let apply = mk::app(st, any, input);
    let (ty, _) = k.type_of(st, l, &apply)?;
    let (premise, _) = pi(st, ty)?;
    let (body, at) = at_size(&known, st, eq, premise)?;
    let fit = prove(st, at)?;
    let proof = eq.transport(st, body, fit);
    Some(mk::app(st, apply, proof))
}
