//! `core.check.erase` (RFC 0023): the signature and body of an erased
//! function, and the absence of a cycle among a program's erased functions.
//! A port of `ErasedSig`, `ErasedBody` and `erasedAcyclic` of
//! `lean/Proverb/CoreSpec`, field for field.

use super::check::{Chk, CoreError, Rule};
use super::kernel::{Kernel, lookup};
use super::{Arg, Callee, FnResult, FnSig, Operand, Place, RVal, Reading, Stmt};
use proverb_store::terms::Store;

macro_rules! need {
    ($cond:expr, $r:expr, $($msg:tt)*) => {
        if !$cond {
            return Err(CoreError::new($r, format!($($msg)*)));
        }
    };
}

fn place_ok(p: &Place) -> bool {
    match p {
        Place::Loc { .. } => true,
        Place::Stat { .. } => false,
        Place::Field { p, .. } | Place::Payload { p, .. } | Place::AnyPayload { p } => place_ok(p),
        Place::ElemAt { p, .. } => place_ok(p),
        Place::Elem { p, index, .. } => place_ok(p) && operand_ok(index),
        Place::Fixed { p, .. } => place_ok(p),
        Place::Range { p, lo, hi, .. } => place_ok(p) && operand_ok(lo) && operand_ok(hi),
    }
}

fn operand_ok(o: &Operand) -> bool {
    match o {
        Operand::Copy { p } | Operand::Move { p } => place_ok(p),
        Operand::Const { .. } | Operand::Param { .. } | Operand::OffsetOf { .. } => true,
        Operand::FnAddr { .. } | Operand::StaticAddr { .. } => false,
    }
}

fn arg_ok(a: &Arg) -> bool {
    match a {
        Arg::Val { o } => operand_ok(o),
        Arg::Shr { p }
        | Arg::Mut { p }
        | Arg::Mem { p, .. }
        | Arg::MemAt { p, .. }
        | Arg::Part { p, .. } => place_ok(p),
        Arg::Addr { sum } => sum.registers().all(operand_ok),
        Arg::Group { ps, .. } | Arg::Shrs { ps } | Arg::Muts { ps, .. } => ps.iter().all(place_ok),
    }
}

fn no_static(b: bool) -> Chk<()> {
    need!(
        b,
        Rule::FnEraseBody,
        "a static or a function address in an erased body"
    );
    Ok(())
}

/// `ErasedSig`.
pub fn erased_sig(k: &Kernel<'_>, st: &mut Store, fs: &FnSig) -> Chk<()> {
    for q in &fs.params {
        need!(
            k.erasable(st, &q.1.1),
            Rule::FnEraseSignature,
            "the parameter {} has a runtime type",
            q.0
        );
    }
    let FnResult::Owned { ty } = &fs.ret else {
        return Err(CoreError::new(
            Rule::FnEraseSignature,
            "an erased function yields no places",
        ));
    };
    need!(
        k.erasable(st, ty),
        Rule::FnEraseSignature,
        "the result has a runtime type"
    );
    need!(
        !fs.c_abi && !fs.drop_def,
        Rule::FnEraseSignature,
        "an erased function has no C ABI and implements no drop"
    );
    Ok(())
}

/// `ErasedRVal`.
fn erased_rval(k: &Kernel<'_>, st: &mut Store, r: &RVal) -> Chk<()> {
    match r {
        RVal::Term { .. } => Ok(()),
        RVal::Use { o } | RVal::Transport { o, .. } => no_static(operand_ok(o)),
        RVal::Call { f, args, .. } => {
            let Some(fs) = k.sig(st, &f.callee, &f.evidence) else {
                return Err(super::check::no_sig(&f.callee));
            };
            need!(
                fs.erased,
                Rule::FnEraseBody,
                "a call of a function that is not erased"
            );
            no_static(args.iter().all(arg_ok))
        }
        RVal::CallPtr { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a call through a pointer",
        )),
        RVal::Struct { fields, .. } => no_static(fields.iter().all(|e| operand_ok(&e.1))),
        RVal::Variant { fields: os, .. }
        | RVal::Tuple { elems: os, .. }
        | RVal::Array { elems: os, .. } => no_static(os.iter().all(operand_ok)),
        RVal::Repeated { o, .. } => no_static(operand_ok(o)),
        RVal::Len { p } | RVal::AddrOf { p } | RVal::Ptr { p, .. } => no_static(place_ok(p)),
        RVal::Addr { .. } => Ok(()),
        RVal::Replace { p, o } => no_static(place_ok(p) && operand_ok(o)),
        RVal::AnyMk { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a trait value is not built in an erased body yet",
        )),
    }
}

/// `ErasedBody`.
pub fn erased_body(k: &Kernel<'_>, st: &mut Store, s: &Stmt) -> Chk<()> {
    match s {
        Stmt::Var { x, ty, rest } => {
            need!(
                k.erasable(st, ty),
                Rule::FnEraseBody,
                "the local {x} has a runtime type"
            );
            erased_body(k, st, rest)
        }
        Stmt::Assign { p, r, rest } => {
            no_static(place_ok(p))?;
            erased_rval(k, st, r)?;
            erased_body(k, st, rest)
        }
        Stmt::LetE { rest, .. } | Stmt::EndE { rest, .. } | Stmt::Release { rest, .. } => {
            erased_body(k, st, rest)
        }
        Stmt::Clear { p, rest } | Stmt::Bind { p, rest, .. } => {
            no_static(place_ok(p))?;
            erased_body(k, st, rest)
        }
        Stmt::Unpack { p, rest }
        | Stmt::Destruct { p, rest }
        | Stmt::Pack { p, rest, .. }
        | Stmt::Select { p, rest, .. }
        | Stmt::Address { p, rest, .. }
        | Stmt::Hold { p, rest, .. } => {
            no_static(place_ok(p))?;
            erased_body(k, st, rest)
        }
        Stmt::Case { o, arms, .. } => {
            no_static(operand_ok(o))?;
            arms.iter().try_for_each(|a| erased_body(k, st, &a.1.1))
        }
        Stmt::SelectVal { o, rest, .. } => {
            no_static(operand_ok(o))?;
            erased_body(k, st, rest)
        }
        Stmt::CasePlace { p, arms, .. } => {
            no_static(place_ok(p))?;
            arms.iter().try_for_each(|a| erased_body(k, st, &a.1))
        }
        Stmt::Join { body, rest, .. } => {
            erased_body(k, st, body)?;
            erased_body(k, st, rest)
        }
        Stmt::Jump { .. } => Ok(()),
        Stmt::Ret { o, .. } => no_static(operand_ok(o)),
        Stmt::Loop { .. } | Stmt::Continue { .. } | Stmt::Break { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a loop in an erased body",
        )),
        Stmt::Absurd { .. } => Ok(()),
        Stmt::RetPlaces { .. } => Err(CoreError::new(
            Rule::FnEraseSignature,
            "an erased function yields no places",
        )),
        Stmt::HoldCall { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "an accessor call in an erased body",
        )),
        Stmt::Asm { .. }
        | Stmt::EndAsm { .. }
        | Stmt::Labels { .. }
        | Stmt::Branch { .. }
        | Stmt::Goto { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "asm code in an erased body",
        )),
        Stmt::Enter { .. } => Err(CoreError::new(Rule::FnEraseBody, "enter in an erased body")),
        Stmt::OpenAny { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a trait value is not opened or built in an erased body yet",
        )),
    }
}

/// Visit the statements of each chain in source order. Recurse only
/// into nested chains, carrying the path used for source diagnostics.
pub fn statements<'s>(body: &'s Stmt, mut visit: impl FnMut(&'s Stmt, &[u32])) {
    fn walk<'s>(mut s: &'s Stmt, path: &mut Vec<u32>, visit: &mut impl FnMut(&'s Stmt, &[u32])) {
        path.push(0);
        loop {
            visit(s, path);
            let mut branch = |i: usize, nested| {
                path.push(i as u32);
                walk(nested, path, visit);
                path.pop();
            };
            s = match s {
                Stmt::Var { rest, .. }
                | Stmt::Assign { rest, .. }
                | Stmt::LetE { rest, .. }
                | Stmt::Unpack { rest, .. }
                | Stmt::Destruct { rest, .. }
                | Stmt::Pack { rest, .. }
                | Stmt::Select { rest, .. }
                | Stmt::Address { rest, .. }
                | Stmt::SelectVal { rest, .. }
                | Stmt::Asm { rest, .. }
                | Stmt::EndAsm { rest, .. }
                | Stmt::EndE { rest, .. }
                | Stmt::Clear { rest, .. }
                | Stmt::Bind { rest, .. }
                | Stmt::Hold { rest, .. }
                | Stmt::Release { rest, .. }
                | Stmt::HoldCall { rest, .. }
                | Stmt::Enter { rest, .. } => rest,
                Stmt::OpenAny { body, .. } => {
                    branch(0, body);
                    break;
                }
                Stmt::Case { arms, .. } => {
                    for (i, a) in arms.iter().enumerate() {
                        branch(i, &a.1.1)
                    }
                    break;
                }
                Stmt::CasePlace { arms, .. } => {
                    for (i, a) in arms.iter().enumerate() {
                        branch(i, &a.1)
                    }
                    break;
                }
                Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                    branch(0, body);
                    branch(1, rest);
                    break;
                }
                Stmt::Labels { points, rest } => {
                    for (i, (_, body)) in points.iter().enumerate() {
                        branch(i + 1, body);
                    }
                    branch(0, rest);
                    break;
                }
                Stmt::Branch { taken, rest, .. } => {
                    branch(0, taken);
                    rest
                }
                Stmt::Goto { taken, .. } => {
                    branch(0, taken);
                    break;
                }
                Stmt::Jump { .. }
                | Stmt::Continue { .. }
                | Stmt::Break { .. }
                | Stmt::Ret { .. }
                | Stmt::RetPlaces { .. }
                | Stmt::Absurd { .. } => break,
            };
            *path.last_mut().unwrap() += 1;
        }
        path.pop();
    }
    walk(body, &mut Vec::new(), &mut visit);
}

pub fn target(s: &Stmt) -> Option<&super::Target> {
    match s {
        Stmt::Assign {
            r: RVal::Call { f, .. },
            ..
        }
        | Stmt::Branch {
            r: RVal::Call { f, .. },
            ..
        }
        | Stmt::Goto {
            r: RVal::Call { f, .. },
            ..
        }
        | Stmt::HoldCall { f, .. }
        | Stmt::Enter { f, .. } => Some(f),
        _ => None,
    }
}

/// Each call contributes one outstanding obligation to its caller.
/// Parallel edges are counted in both directions. The order in which
/// leaves are removed cannot change the surviving set.
struct Calls {
    remaining: Vec<usize>,
    callers: Vec<Vec<usize>>,
}

impl Calls {
    fn new(n: usize) -> Self {
        Self {
            remaining: vec![0; n],
            callers: vec![Vec::new(); n],
        }
    }

    fn add(&mut self, caller: usize, callee: usize) {
        self.remaining[caller] += 1;
        self.callers[callee].push(caller);
    }

    fn reduce(mut self) -> Vec<usize> {
        let mut ready: Vec<_> = (0..self.remaining.len())
            .filter(|&i| self.remaining[i] == 0)
            .collect();
        while let Some(done) = ready.pop() {
            for &caller in &self.callers[done] {
                self.remaining[caller] -= 1;
                if self.remaining[caller] == 0 {
                    ready.push(caller);
                }
            }
        }
        self.remaining
    }
}

/// `erasedAcyclic` after declaration and body uniqueness checks. Report
/// every surviving caller, including paths into a cycle, in input order.
pub fn erased_acyclic(
    traits: &crate::layered::LayeredVec<super::TraitDecl>,
    impls: &crate::layered::LayeredVec<super::Impl>,
    fns: &[(&str, Reading<'_>)],
) -> Chk<()> {
    use crate::intern::FxMap;

    let slots: FxMap<_, _> = fns
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (*name, i))
        .collect();
    let mut calls = Calls::new(fns.len());
    let mut members = FxMap::default();
    for (caller, (_, body)) in fns.iter().enumerate() {
        statements(body, |s, _| {
            let Some(f) = target(s) else { return };
            match &f.callee {
                Callee::Fn { g } => {
                    if let Some(&callee) = slots.get(g.as_str()) {
                        calls.add(caller, callee);
                    }
                }
                Callee::Member { r#trait, m, .. } => {
                    // Every implementation and the trait default are possible.
                    // Resolve each distinct pair once, including misses.
                    let targets = members
                        .entry((r#trait.as_str(), m.as_str()))
                        .or_insert_with(|| {
                            impls
                                .iter()
                                .filter(|i| &i.r#trait == r#trait)
                                .filter_map(|i| lookup(&i.members, m.as_str()))
                                .chain(
                                    traits
                                        .iter()
                                        .filter(|t| &t.name == r#trait)
                                        .filter_map(|t| lookup(&t.defaults, m.as_str())),
                                )
                                .filter_map(|g| slots.get(g.as_str()).copied())
                                .collect::<Vec<_>>()
                        });
                    for &callee in targets.iter() {
                        calls.add(caller, callee);
                    }
                }
            }
        });
    }
    let remaining = calls.reduce();
    let names: Vec<_> = fns
        .iter()
        .zip(remaining)
        .filter_map(|(&(name, _), n)| (n != 0).then_some(name))
        .collect();
    if !names.is_empty() {
        return Err(CoreError::new(
            Rule::FnEraseBody,
            format!(
                "the erased functions [{}] call each other in a cycle",
                names.join(", ")
            ),
        )
        .because(super::error::Cause::ErasedCycle(names[0].to_string())));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::Calls;

    #[test]
    fn every_four_node_graph_matches_ordered_leaf_removal() {
        for edges in 0..=u16::MAX {
            let edge = |i: usize, j: usize| edges & (1 << (4 * i + j)) != 0;
            let mut calls = Calls::new(4);
            for i in 0..4 {
                for j in 0..4 {
                    if edge(i, j) {
                        calls.add(i, j);
                        calls.add(i, j);
                    }
                }
            }
            let mut left = [true; 4];
            while let Some(i) = (0..4).find(|&i| left[i] && !(0..4).any(|j| left[j] && edge(i, j)))
            {
                left[i] = false;
            }
            for (n, expected) in calls.reduce().into_iter().zip(left) {
                assert_eq!(n != 0, expected, "graph {edges:04x}");
            }
        }
    }
}
