//! Labels and jumps of asm code (`asm.jump`, `asm.label`): the entries of a
//! label, which statements control reaches, and where a name is in scope.

use super::{Fcx, exprs, first_expr, last_segment};
use crate::asm_flow::{Flow, Step};
use crate::codes;
use crate::items::{FnSig, Mode, Sigs};
use crate::ty::{Kind, Ty};
use proverb_resolve::package::World;
use proverb_resolve::{Def, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};

/// Which parameter of an instruction is the label it jumps to, for one that
/// is a jump (`asm.jump`).
pub(crate) fn label_parameter(world: &World, sigs: &Sigs, f: &FnSig) -> Option<usize> {
    f.instruction.as_ref()?;
    f.params.iter().position(
        |p| matches!(sigs.interner.global_kind(p.ty), Kind::Adt(id, _) if world.is_label(id)),
    )
}

/// The entries of the `needs` of a label.
pub(crate) fn label_needs(label: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    label
        .child(K::Needs)
        .into_iter()
        .flat_map(|needs| needs.children())
        .filter(|entry| entry.kind() == K::ContractItem)
}

/// The call that a statement of asm code is, if it is one.
pub(crate) fn statement_call(s: Node<'_>) -> Option<Node<'_>> {
    let mut e = match s.kind() {
        K::ExprStmt => first_expr(s)?,
        K::LetStmt => s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| super::is_expr(c.kind()))?,
        _ => return None,
    };
    while matches!(e.kind(), K::WithPerms | K::ParenExpr) {
        e = first_expr(e)?;
    }
    (e.kind() == K::CallExpr).then_some(e)
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// The label that a call jumps to, by the token that declares it, if it
    /// is a call of a jump. The inner `None`: no label is written there.
    pub(super) fn jump_target(&self, call: Node<'r>) -> Option<Option<u32>> {
        let name = first_expr(call).and_then(last_segment)?;
        let Some(Def::Item(id)) = self.cx.reader.def(self.file, name.index()) else {
            return None;
        };
        let f = &self.cx.sigs.fns[self.cx.sigs.fn_of_item.get(&id)?.0 as usize];
        let world = &self.cx.reader.unrecorded().world;
        let at = label_parameter(world, self.cx.sigs, f)?;
        let label = call
            .child(K::Args)
            .and_then(|args| exprs(args).get(at).copied())
            .filter(|label| label.kind() == K::LabelExpr)
            .and_then(|label| label.child(K::Label));
        let declared = label.and_then(|label| self.cx.reader.def(self.file, label.index()));
        Some(match declared {
            Some(Def::Local(label)) => Some(label.decl),
            _ => None,
        })
    }

    /// `'next` where an instruction takes a label.
    pub(super) fn label_expr(&mut self, n: Node<'r>) -> Ty {
        let world = &self.cx.reader.unrecorded().world;
        match self.asm_arch.and_then(|arch| world.label_type(arch)) {
            Some(id) => {
                let none = self.tys.mk_list(&[]);
                self.mk(Kind::Adt(id, none))
            }
            None => {
                self.report(Diagnostic::new(
                    proverb_resolve::codes::NOT_YET,
                    "a label here is not supported yet",
                    n.span(),
                    "the compiler cannot use this label yet",
                ));
                self.error_ty()
            }
        }
    }

    /// `'next: needs(h: @(P), ..)`: each entry is known after the label, by
    /// its name if it has one.
    pub(super) fn label_statement(&mut self, s: Node<'r>) {
        for entry in label_needs(s) {
            let Some(proof) = entry.proof_annotation() else {
                self.report(
                    Diagnostic::new(
                        proverb_resolve::codes::NOT_YET,
                        "a label that asks for something other than a proof is not supported yet",
                        entry.span(),
                        "the compiler cannot carry this entry yet",
                    )
                    .note("proofs, as in `needs(@(P))`, are supported"),
                );
                continue;
            };
            self.propositions(proof);
            if let Some(name) = entry.child(K::Ident) {
                let ty = self.mk(Kind::Proof);
                self.stated.insert(name.index(), proof.index());
                self.bind(name, ty, false, Mode::Val);
            }
        }
    }

    /// Whether a function is a jump (`asm.jump`).
    pub(super) fn jumps(&self, f: &FnSig) -> bool {
        label_parameter(&self.cx.reader.unrecorded().world, self.cx.sigs, f).is_some()
    }

    /// What the label that `call` jumps to asks for, if it is a jump:
    /// `# (..)` has it after the entries of the instruction
    /// (`asm.label.facts`).
    pub(super) fn entries_at_label(&self, call: Node<'r>) -> Vec<Node<'r>> {
        let label = self.jump_target(call).flatten();
        label
            .and_then(|token| self.cx.reader.node(self.file, token).parent())
            .map(|label| label_needs(label).collect())
            .unwrap_or_default()
    }

    /// A proof written at a jump for an entry of the label.
    pub(super) fn label_argument(&mut self, a: Node<'r>, jump: &str, entry: Node<'r>) {
        let name = entry
            .child(K::Ident)
            .map_or("proof", |name| name.text(self.text));
        let proof = self.mk(Kind::Proof);
        let parameter = (name, Mode::Val, proof, entry.span(), self.file);
        self.check_parameter_argument(a, jump, parameter);
    }

    /// Where control goes in the statements `items` of a block's asm code,
    /// each with whether it is known not to finish. `None`: a jump has no
    /// label to go to, which is an error already.
    fn asm_steps(&self, items: &[(Node<'r>, bool)]) -> Option<Vec<Step>> {
        let label_at = |token: u32| {
            items.iter().position(|(s, _)| {
                s.kind() == K::LabelStmt && s.child(K::Label).is_some_and(|l| l.index() == token)
            })
        };
        items
            .iter()
            .map(|&(s, never)| {
                if s.kind() == K::LabelStmt {
                    return Some(Step::Label);
                }
                let target = statement_call(s).and_then(|call| self.jump_target(call));
                Some(match target {
                    Some(label) => Step::Jump {
                        to: label_at(label?)?,
                        always: never,
                    },
                    None if never => Step::End,
                    None => Step::Line,
                })
            })
            .collect()
    }

    /// Report the first statement that control does not reach
    /// (`ops.reachable`) and each name used where it is not in scope
    /// (`asm.label.facts`). Gives whether control reaches the end.
    pub(super) fn asm_flow(&mut self, items: &[(Node<'r>, bool)]) -> bool {
        let Some(steps) = self.asm_steps(items) else {
            return true;
        };
        let flow = Flow::of(steps);
        if let Some(i) = (0..items.len()).find(|&i| !flow.reaches(i)) {
            let (s, _) = items[i];
            match s.child(K::Label).filter(|_| s.kind() == K::LabelStmt) {
                Some(label) => {
                    let name = label.text(self.text);
                    self.report(
                        Diagnostic::new(
                            codes::UNREACHABLE_STATEMENT,
                            format!("no path from the start of the block reaches `{name}`"),
                            label.span(),
                            "control never gets here",
                        )
                        .help(
                            "jump to it from code that runs, or remove the label and what is after it",
                        ),
                    );
                }
                // the statement before it does not finish
                None => self.unreachable_statement(s, items[i - 1].0.span()),
            }
        }
        if flow.has_labels() {
            self.names_at_labels(items, &flow);
        }
        self.register_names(items, &flow);
        flow.reaches(items.len())
    }

    fn names_at_labels(&mut self, items: &[(Node<'r>, bool)], flow: &Flow) {
        let item_of = |token: u32| {
            let after = items.partition_point(|(s, _)| s.index() <= token);
            let i = after.checked_sub(1)?;
            (token < items[i].0.end_index()).then_some(i)
        };
        let mut reported = vec![];
        for (use_, (s, _)) in items.iter().enumerate() {
            for token in s.index()..s.end_index() {
                let Some(Def::Local(local)) = self.cx.reader.def(self.file, token) else {
                    continue;
                };
                if matches!(local.kind, LocalKind::Register | LocalKind::Label) {
                    continue;
                }
                let Some(declares) = item_of(local.decl) else {
                    continue;
                };
                if declares == use_ || flow.sees(declares, use_) || reported.contains(&local.decl) {
                    continue;
                }
                reported.push(local.decl);
                let name = self.cx.reader.node(self.file, token);
                let shown = name.text(self.text);
                let mut d = Diagnostic::new(
                    codes::ASM_CODE,
                    format!("no `{shown}` is in scope here"),
                    name.span(),
                    "not declared on every path to here",
                );
                let label = items[..=use_]
                    .iter()
                    .rev()
                    .find_map(|(s, _)| s.child(K::Label).filter(|_| s.kind() == K::LabelStmt));
                if let Some(label) = label {
                    let to = label.text(self.text);
                    d = d.also(
                        label.span(),
                        format!("a jump to `{to}` goes past where `{shown}` is declared"),
                    );
                }
                self.report(
                    d.help("declare it before the jump, or ask for it in the `needs` of the label"),
                );
            }
        }
    }
}
