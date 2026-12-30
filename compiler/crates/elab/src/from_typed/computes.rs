//! A decider computes (`logic.decide.computes`): neither its `bool` nor a
//! logic fn that this calls uses `classical!`.

use super::{Env, LogicDef};
use proverb_core::chapter13::TmTree;
use std::collections::BTreeSet;

/// `classical!` (`logic.classical`).
const CLASSICAL: &str = "Prop.classical";

/// The check of the deciders of one program, up to the first that does not
/// compute.
pub(super) struct Computes<'e> {
    env: &'e Env,
    /// The logic fns read, each once for all the deciders that call it.
    read: BTreeSet<String>,
}

impl<'e> Computes<'e> {
    pub fn new(env: &'e Env) -> Self {
        Computes {
            env,
            read: BTreeSet::new(),
        }
    }

    /// The logic fns that lead from `value` to a use of `classical!`, each
    /// called by the one before it, on a shortest way there. `None` if there
    /// is no such use.
    pub fn classical(&mut self, value: &TmTree) -> Option<Vec<String>> {
        // the fns to read, each with the place here of the one that calls it
        let mut calls: Vec<(String, &LogicDef, Option<usize>)> = vec![];
        let (mut body, mut caller) = (value, None);
        for next in 0.. {
            for name in body.constants() {
                if name == CLASSICAL {
                    let way = std::iter::successors(caller, |&i: &usize| calls[i].2);
                    let mut way: Vec<_> = way.map(|i| calls[i].0.clone()).collect();
                    way.reverse();
                    return Some(way);
                }
                if let Some(def) = self.env.logic_fns.get(name)
                    && returns_value(def)
                    && self.read.insert(name.to_string())
                {
                    calls.push((name.to_string(), def, caller));
                }
            }
            let (_, def, _) = calls.get(next)?;
            (body, caller) = (&def.value, Some(next));
        }
        None
    }
}

/// Whether a call of the fn is a value: a proof or a proposition computes
/// nothing.
pub(super) fn returns_value(def: &LogicDef) -> bool {
    let mut ty: &TmTree = &def.ty;
    while let TmTree::Pi { body, .. } = ty {
        ty = body;
    }
    def.level != 0 && *ty != TmTree::Sort { u: 0.into() }
}
