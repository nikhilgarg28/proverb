//! `e by p`: a proof slot on a primitive operation (`ops.by`, RFC 0036).
//!
//! The typer checks that the operation has an obligation (`ops.by.ops`,
//! P0323), that `p` is a proof, and, for a proof term, that every operand
//! has a name in logic (`ops.by.operands`, P0324). That `p` proves exactly
//! the obligation (`ops.by.prop`) is the kernel's to check.

use super::strategy::Evidence;
use super::{Exp, Fcx, Reason, exprs, first_expr};
use crate::codes;
use crate::items::GenericKind;
use crate::ty::{Kind, Ty};
use proverb_syntax::{Diagnostic, Kind as K, Node};

/// What an operation written before `by` owes.
enum Owes {
    /// a proof, of the obligation of a primitive of the core
    Proof,
    /// nothing: no proof can be given
    Nothing,
    /// the operation is a call of a library member, which states its
    /// obligation in `needs`
    Library,
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// `e by p`, checked against what is expected of `e`.
    pub(super) fn by_expr(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let parts = exprs(n);
        let Some(&e) = parts.first() else {
            return self.error_ty();
        };
        let p = parts.get(1).copied();
        let target = Self::through_parens(e);
        let operation = operation(target);
        let was = std::mem::replace(&mut self.by_operands, true);
        // A value that is no operation may be moved to a type with equal
        // logical arguments (`logic.transport`), so its own type is not
        // the expected one.
        let t = self.check_place(
            e,
            if operation { exp } else { None },
            self.mutable_place == Some(n.index()),
        );
        self.by_operands = was;
        if !operation {
            if let Some(moved) = self.transported(t) {
                if let Some(p) = p {
                    self.transport_proofs(p);
                }
                self.expect(n, moved, exp);
                return moved;
            }
            self.expect(e, t, exp);
        }
        // The function of a constant's value checks the proof. What proofs
        // read of it is the number, whose operations owe nothing.
        if operation && self.run_time_text {
            return t;
        }
        let owes = self.owes(target);
        match owes {
            Owes::Proof => {}
            Owes::Nothing | Owes::Library => {
                let shown = self.text[target.span().start as usize..target.span().end as usize]
                    .trim()
                    .to_string();
                let span = n.span();
                let d = match owes {
                    Owes::Library => Diagnostic::new(
                        codes::NO_PROOF_SLOT,
                        format!("`{shown}` is a call of a library member, which takes its proof in the call"),
                        span,
                        "`by` after it",
                    )
                    .note("`by` gives the proof of a built-in operation on built-in types")
                    .help(match self.member_form(target) {
                        Some(call) => format!(
                            "write the member call and pass the proof by name, as `{call} # {{bound: h}}`"
                        ),
                        None => "write the method call and pass the proof with `#`, as `v.index(i) # (h)`".to_string(),
                    }),
                    _ => Diagnostic::new(
                        codes::NO_PROOF_SLOT,
                        format!("`{shown}` needs no proof"),
                        span,
                        "`by` after it",
                    )
                    .note("`by` gives the proof of an operation that has an obligation: integer arithmetic, a narrowing `as`, an index or range of an array or slice, `prove!`")
                    .help("remove `by` and its proof"),
                };
                self.report(d);
            }
        }
        if let Some(p) = p {
            self.by_proof(p, target, matches!(owes, Owes::Proof));
        }
        t
    }

    /// `t` with each logical argument left to infer, when `t` is a struct,
    /// enum or union applied to logical arguments: the type a transport of
    /// a value of `t` has here, fixed by where the value goes. That the
    /// proofs show each changed argument equal is the core's to check;
    /// this stage does not see their propositions.
    fn transported(&mut self, t: Ty) -> Option<Ty> {
        let t = self.shallow(t);
        let Kind::Adt(id, l) = self.kind(t) else {
            return None;
        };
        let generics = &self.cx.sigs.adts.get(&id)?.generics;
        let logical: Vec<bool> = generics
            .iter()
            .map(|g| g.kind == GenericKind::Logical || g.opaque_index.is_some())
            .collect();
        if !logical.contains(&true) {
            return None;
        }
        let args: Vec<Ty> = self.tys.list(l).to_vec();
        let args: Vec<Ty> = args
            .into_iter()
            .enumerate()
            .map(|(i, a)| {
                if logical.get(i).copied().unwrap_or(false) {
                    self.fresh(super::VarKind::Any)
                } else {
                    a
                }
            })
            .collect();
        let l = self.tys.mk_list(&args);
        Some(self.mk(Kind::Adt(id, l)))
    }

    /// The proofs of a transport, `h` or `(h, ..)`: each `_` or a proof
    /// term, checked as logical code.
    fn transport_proofs(&mut self, p: Node<'r>) {
        let proofs = if p.kind() == K::TupleExpr {
            exprs(p)
        } else {
            vec![p]
        };
        for p in proofs {
            // `_` too: a proof found later, of the equality where the
            // core pairs it with the argument that changes
            let proof = self.mk(Kind::Proof);
            let exp = Exp {
                ty: proof,
                why: self.why(p.span(), Reason::Said("`by` gives a proof of an equality")),
            };
            self.logical(|s| {
                s.check(p, Some(&exp));
            });
        }
    }

    /// An operator on a type that is not built in, written as the call of
    /// its trait's member (`ops.trait.forms`): `a.add(b)` for `a + b`.
    fn member_form(&self, target: Node<'r>) -> Option<String> {
        let prefix = target.kind() == K::PrefixExpr;
        let op = target
            .children()
            .filter(|c| c.is_token() && !matches!(c.kind(), K::LParen | K::RParen))
            .map(|c| &self.text[c.span().start as usize..c.span().end as usize])
            .collect::<String>();
        let (_, name) = super::operator_member(&op, prefix)?;
        let text = |n: Node<'r>| self.text[n.span().start as usize..n.span().end as usize].trim();
        let operands = exprs(target);
        let (receiver, rest) = operands.split_first()?;
        let args = rest.iter().map(|&a| text(a)).collect::<Vec<_>>().join(", ");
        Some(format!("{}.{name}({args})", text(*receiver)))
    }

    fn through_parens(mut e: Node<'r>) -> Node<'r> {
        while e.kind() == K::ParenExpr
            && exprs(e).len() == 1
            && let Some(inner) = first_expr(e)
        {
            e = inner;
        }
        e
    }

    /// The type checking found for an operand under `by`.
    fn operand_ty(&self, n: Node<'r>) -> Option<Ty> {
        self.by_types
            .iter()
            .rev()
            .find(|(at, _)| *at == n.index())
            .map(|(_, t)| *t)
    }

    fn int_operand(&self, n: Node<'r>) -> Option<bool> {
        let t = self.operand_ty(n)?;
        match self.kind(t) {
            Kind::Int(i) => Some(i.signed()),
            Kind::Var(v) if self.vars[v as usize].kind == super::VarKind::Int => Some(false),
            _ => None,
        }
    }

    /// `ops.by.ops`: whether the operation owes a proof.
    fn owes(&self, target: Node<'r>) -> Owes {
        if self.logic {
            return match target.kind() {
                K::ProveExpr => Owes::Proof,
                _ => Owes::Nothing,
            };
        }
        let operator = |n: Node<'r>| -> String {
            let toks: Vec<Node<'r>> = n
                .children()
                .filter(|c| c.is_token() && !matches!(c.kind(), K::LParen | K::RParen))
                .collect();
            match (toks.first(), toks.last()) {
                (Some(a), Some(b)) => {
                    self.text[a.span().start as usize..b.span().end as usize].to_string()
                }
                _ => String::new(),
            }
        };
        match target.kind() {
            K::ProveExpr => Owes::Proof,
            K::BinExpr | K::AssignExpr => {
                let op = operator(target);
                let op = op
                    .strip_suffix('=')
                    .filter(|_| target.kind() == K::AssignExpr && op != "=")
                    .unwrap_or(&op);
                let Some(&lhs) = exprs(target).first() else {
                    return Owes::Nothing;
                };
                match (op, self.int_operand(lhs)) {
                    ("+" | "-" | "*" | "/" | "%" | "<<", Some(_)) => Owes::Proof,
                    ("+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "&" | "|" | "^", None)
                        if !self.builtin_scalar(lhs) =>
                    {
                        Owes::Library
                    }
                    _ => Owes::Nothing,
                }
            }
            K::PrefixExpr if target.child(K::Minus).is_some() => {
                let operand = first_expr(target);
                match operand.and_then(|o| self.int_operand(o)) {
                    // a negative literal is a value, not an operation
                    Some(true) if operand.is_some_and(|o| o.kind() != K::Lit) => Owes::Proof,
                    None if operand.is_some_and(|o| !self.builtin_scalar(o)) => Owes::Library,
                    _ => Owes::Nothing,
                }
            }
            K::CastExpr => {
                let (Some(value), Some(to)) = (first_expr(target), self.operand_ty(target)) else {
                    return Owes::Nothing;
                };
                match (self.operand_ty(value).map(|t| self.kind(t)), self.kind(to)) {
                    (Some(Kind::Int(from)), Kind::Int(to)) if narrows(from, to) => Owes::Proof,
                    _ => Owes::Nothing,
                }
            }
            K::IndexExpr => {
                let parts = exprs(target);
                let (Some(&base), index) = (parts.first(), parts.get(1).copied()) else {
                    return Owes::Nothing;
                };
                // a step before the index leads to what is indexed
                // (`ops.deref.index`)
                let indexed = match self.steps.get(&target.index()) {
                    Some(step) => Some(step.to),
                    None => self.operand_ty(base),
                };
                match indexed.map(|t| self.kind(t)) {
                    Some(Kind::Array(..) | Kind::Slice(_)) => {
                        // `v[..]` is the whole and owes nothing
                        let whole =
                            index.is_some_and(|i| i.kind() == K::RangeExpr && exprs(i).is_empty());
                        if whole { Owes::Nothing } else { Owes::Proof }
                    }
                    Some(Kind::Unknown | Kind::Error) | None => Owes::Nothing,
                    _ => Owes::Library,
                }
            }
            _ => Owes::Nothing,
        }
    }

    /// Whether an operand is of a built-in scalar type, on which an
    /// operator is the built-in one (`ops.trait`).
    fn builtin_scalar(&self, n: Node<'r>) -> bool {
        matches!(
            self.operand_ty(n).map(|t| self.kind(t)),
            Some(
                Kind::Int(_)
                    | Kind::Float(_)
                    | Kind::Bool
                    | Kind::Char
                    | Kind::Unknown
                    | Kind::Error
                    | Kind::Var(_)
            ) | None
        )
    }

    /// `p`: `_`, a strategy, or a proof term, which is about operands that
    /// have a name in logic (`ops.by.operands`).
    fn by_proof(&mut self, p: Node<'r>, target: Node<'r>, owed: bool) {
        if self.evidence(p) == Evidence::Strategy || p.kind() == K::Hole {
            return;
        }
        if owed && let Some(bad) = self.unnamed_operand(target) {
            let shown = self.text[bad.span().start as usize..bad.span().end as usize]
                .trim()
                .to_string();
            self.report(
                Diagnostic::new(
                    codes::UNNAMED_OPERAND,
                    format!("the proof is about `{shown}`, which has no name in logic"),
                    bad.span(),
                    "an operand the proposition cannot name",
                )
                .note("a proof given with `by` is of a proposition about the operands, and a call, a block or what a value leads to is not a value the logic can name")
                .help("bind it to a local first, `let x = ..;`, and use `x`; or write `by linear`"),
            );
        }
    }

    /// `ops.by.operands`: the first operand of the operation that has no
    /// name in logic.
    fn unnamed_operand(&self, target: Node<'r>) -> Option<Node<'r>> {
        let operands: Vec<Node<'r>> = match target.kind() {
            K::ProveExpr => return None,
            _ => exprs(target),
        };
        if self.steps.contains_key(&target.index()) {
            return operands.first().copied();
        }
        operands.into_iter().find(|o| !self.named(*o))
    }

    /// The place that a step yields has no name in logic (`ops.deref.index`).
    fn named(&self, n: Node<'r>) -> bool {
        if self.steps.contains_key(&n.index()) {
            return false;
        }
        match n.kind() {
            K::PathExpr | K::Lit => true,
            K::ParenExpr | K::FieldExpr => exprs(n).iter().all(|e| self.named(*e)),
            K::IndexExpr | K::BinExpr | K::CastExpr | K::RangeExpr => {
                exprs(n).iter().all(|e| self.named(*e))
            }
            K::PrefixExpr => exprs(n).iter().all(|e| self.named(*e)),
            K::ByExpr => first_expr(n).is_some_and(|e| self.named(e)),
            K::MethodCall
                if matches!(
                    self.builtins.get(&n.index()),
                    Some((super::BuiltinOp::Length, _))
                ) =>
            {
                first_expr(n).is_some_and(|recv| self.named(recv))
            }
            _ => false,
        }
    }
}

/// Whether `target` is an operation that may owe a proof (`ops.by.ops`),
/// which `by` then gives; any other value under `by` is transported
/// (`logic.transport`) or owes nothing.
pub(crate) fn operation(target: Node<'_>) -> bool {
    matches!(
        target.kind(),
        K::ProveExpr | K::BinExpr | K::AssignExpr | K::PrefixExpr | K::CastExpr | K::IndexExpr
    )
}

/// Whether a conversion from `from` to `to` may fail (`ops.as.value`), on
/// some target: `usize` and `isize` are 32 or 64 bits wide.
fn narrows(from: crate::ty::IntTy, to: crate::ty::IntTy) -> bool {
    use crate::ty::IntTy as I;
    // The two occurrences of a word type always share a target width.
    if from == to {
        return false;
    }
    let widths = |t: I| match t {
        I::I8 | I::U8 => (8, 8),
        I::I16 | I::U16 => (16, 16),
        I::I32 | I::U32 => (32, 32),
        I::I64 | I::U64 => (64, 64),
        I::I128 | I::U128 => (128, 128),
        I::Isize | I::Usize => (32, 64),
    };
    let ((_, from_max), (to_min, _)) = (widths(from), widths(to));
    match (from.signed(), to.signed()) {
        (false, false) | (true, true) => to_min < from_max,
        (false, true) => to_min <= from_max,
        (true, false) => true,
    }
}
