//! Names that asm code gives to registers, `let acc = &mut rax;`
//! (`asm.reg`): while one is in scope, the register is used by that name
//! only (`values.alias.exclusive`).

use super::asm_jump::statement_call;
use super::{Fcx, first_expr, last_segment};
use crate::asm_flow::Flow;
use crate::codes;
use crate::items::Mode;
use proverb_resolve::{Def, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};

/// `let acc = &mut rax;`, as far as its form goes: the name, what it is a
/// name of, and whether by `&mut`.
pub(crate) fn named_place(s: Node<'_>) -> Option<(Node<'_>, Node<'_>, bool)> {
    if s.kind() != K::LetStmt {
        return None;
    }
    let name = s.child(K::IdentPat)?.child(K::Ident)?;
    let init = (s.children())
        .skip_while(|c| c.kind() != K::Eq)
        .find(|c| super::is_expr(c.kind()))?;
    if init.kind() != K::RefExpr {
        return None;
    }
    Some((name, first_expr(init)?, init.child(K::Mut).is_some()))
}

/// Where the names that the statement `s` of asm code declares go out of
/// scope before the block ends: at the end of the `if` on `cfg!` that it
/// was written in, whose statements stand in its place (`asm.code`).
fn scope_end(s: Node<'_>) -> Option<u32> {
    let after = s
        .parent()?
        .children()
        .skip_while(|c| c.index() != s.index());
    let mut inner = 0;
    for c in after {
        match c.kind() {
            K::BranchOpen => inner += 1,
            K::BranchClose if inner == 0 => return Some(c.span().start),
            K::BranchClose => inner -= 1,
            _ => {}
        }
    }
    None
}

/// A name of a register, declared by the statement `at`.
struct Name<'r> {
    at: usize,
    /// where its scope ends, if before the block does
    end: Option<u32>,
    name: Node<'r>,
    register: u32,
    mutable: bool,
}

/// A use of a register by one of its names: by that of `names`, or by its
/// own. `by`: the instruction that uses it without writing it.
struct Use<'r> {
    span: Node<'r>,
    register: u32,
    name: Option<usize>,
    writes: bool,
    by: Option<&'r str>,
}

impl Name<'_> {
    /// Whether it is in scope in the statement `i`, which is `s`.
    fn holds_in(&self, i: usize, s: Node<'_>, flow: &Flow) -> bool {
        self.at < i && self.end.is_none_or(|end| s.span().start < end) && flow.sees(self.at, i)
    }
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// Report the first use in each statement of asm code of a register that
    /// another name holds.
    pub(super) fn register_names(&mut self, items: &[(Node<'r>, bool)], flow: &Flow) {
        let mut names: Vec<Name<'r>> = vec![];
        for (i, (s, _)) in items.iter().enumerate() {
            let Some((name, place, mutable)) = named_place(*s) else {
                continue;
            };
            if place.kind() != K::PathExpr || !self.names_register(place) {
                continue;
            }
            let Some((register, _)) =
                last_segment(place).and_then(|t| self.register_named(&names, t))
            else {
                continue;
            };
            names.push(Name {
                at: i,
                end: scope_end(*s),
                name,
                register,
                mutable,
            });
        }
        if names.is_empty() {
            return;
        }
        for (i, (s, _)) in items.iter().enumerate() {
            let uses = self.register_uses(&names, *s, |n| n.holds_in(i, *s, flow));
            for u in uses {
                let holds = names.iter().enumerate().rev().find(|(k, n)| {
                    let after = u.name.is_none_or(|own| *k > own);
                    after
                        && n.register == u.register
                        && n.holds_in(i, *s, flow)
                        && (n.mutable || u.writes)
                });
                if let Some((_, holds)) = holds {
                    self.register_is_held(&u, holds);
                    break;
                }
            }
        }
    }

    /// The register that the token `t` names, and which of `names` it is.
    fn register_named(&self, names: &[Name<'r>], t: Node<'r>) -> Option<(u32, Option<usize>)> {
        let Some(Def::Local(local)) = self.cx.reader.def(self.file, t.index()) else {
            return None;
        };
        if local.kind == LocalKind::Register {
            return Some((local.decl, None));
        }
        let k = names.iter().position(|n| n.name.index() == local.decl)?;
        Some((names[k].register, Some(k)))
    }

    fn register_uses(
        &self,
        names: &[Name<'r>],
        s: Node<'r>,
        in_scope: impl Fn(&Name<'r>) -> bool,
    ) -> Vec<Use<'r>> {
        let mut out = vec![];
        for i in s.index()..s.end_index() {
            let e = self.cx.reader.node(self.file, i);
            if e.kind() != K::PathExpr {
                continue;
            }
            let Some((register, name)) =
                last_segment(e).and_then(|t| self.register_named(names, t))
            else {
                continue;
            };
            let lent = e.parent().filter(|p| p.kind() == K::RefExpr);
            out.push(Use {
                span: e,
                register,
                name,
                writes: lent.is_some_and(|p| p.child(K::Mut).is_some()),
                by: None,
            });
        }
        // the registers that an instruction takes by its `needs` go by their
        // last name (`asm.instr.needs`)
        let callee = statement_call(s).and_then(|call| last_segment(first_expr(call)?));
        if let Some(callee) = callee
            && let Some(Def::Item(id)) = self.cx.reader.def(self.file, callee.index())
            && let Some(f) = self.cx.sigs.fn_of_item.get(&id)
        {
            let f = &self.cx.sigs.fns[f.0 as usize];
            for slot in f.needs.iter().filter_map(|n| n.permission) {
                let entry = &f.contract_tys[slot];
                let named = names.iter().enumerate().rev();
                let last = named.filter(|(_, n)| in_scope(n)).find(|(_, n)| {
                    (self.locals.get(&n.register)).is_some_and(|l| l.ty == entry.ty)
                });
                let Some((k, n)) = last else { continue };
                out.push(Use {
                    span: callee,
                    register: n.register,
                    // a name by `&` stands for the register only where the
                    // instruction leaves it as it is
                    name: (n.mutable || entry.mode != Mode::Mut).then_some(k),
                    writes: entry.mode == Mode::Mut,
                    by: Some(callee.text(self.text)),
                });
            }
        }
        out
    }

    fn register_is_held(&mut self, u: &Use<'r>, holds: &Name<'r>) {
        let register = self.cx.reader.node(self.file, u.register).text(self.text);
        let used = u.by.map_or(u.span.text(self.text), |_| register);
        let name = holds.name.text(self.text);
        let (mode, message) = match (holds.mutable, u.by) {
            (true, _) => (
                "&mut",
                format!("`{used}` has the name `{name}` here, and is used by that name only"),
            ),
            (false, Some(by)) => (
                "&",
                format!("`{by}` changes `{register}`, which `{name}` holds by `&`"),
            ),
            (false, None) => (
                "&",
                format!("this changes `{register}`, which `{name}` holds by `&`"),
            ),
        };
        let help = if holds.mutable {
            format!("write `{name}`")
        } else {
            format!(
                "copy the value to another register before this, or name it with `let {name} = &mut {register};`"
            )
        };
        let label = if holds.mutable {
            "used by another name"
        } else {
            "changed here"
        };
        self.report(
            Diagnostic::new(codes::ASM_CODE, message, u.span.span(), label)
                .also(holds.name.span(), format!("named by `{mode}`"))
                .help(help),
        );
    }
}
