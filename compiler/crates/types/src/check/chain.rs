//! Comparison chains (`ops.compare.chain`): `0 <= i < n` is checked as
//! its links `0 <= i` and `i < n`, each the comparison it is alone,
//! joined as `&&` joins them where the chain is written. A chain with a
//! wrong link is one error, at the first.

use super::{Exp, Fcx, Reason, Ty};
use crate::codes;
use proverb_syntax::{Diagnostic, Node, Span};

/// A link's operator: its text, where it is written, and the index of its
/// first token, which keys the link as a node keys a lone comparison.
pub(crate) struct Link {
    pub op: String,
    pub span: Span,
    pub key: u32,
}

/// The operands of a chain and the operators between them, in order.
pub(crate) fn parts<'r>(n: Node<'r>, text: &str) -> (Vec<Node<'r>>, Vec<Link>) {
    let mut operands = Vec::new();
    let mut links: Vec<Link> = Vec::new();
    let mut open = false;
    for c in n.children() {
        if c.is_token() {
            let s = c.span();
            if open && let Some(last) = links.last_mut() {
                last.span = Span::new(last.span.start, s.end);
            } else {
                links.push(Link {
                    op: String::new(),
                    span: s,
                    key: c.index(),
                });
                open = true;
            }
        } else {
            operands.push(c);
            open = false;
        }
    }
    for l in &mut links {
        l.op = text[l.span.start as usize..l.span.end as usize].to_string();
    }
    (operands, links)
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// A chain: each operand is checked once, and each link compares its
    /// two operands as it would alone. A `bool` in runtime code and a
    /// proposition in logical code.
    pub(super) fn chain(&mut self, n: Node<'r>) -> Ty {
        let (operands, links) = parts(n, self.text);
        let Some(&first) = operands.first() else {
            return self.unknown();
        };
        let mut lt = self.check(first, None);
        let mut left = first.span();
        // after a link that is an error, the operands after it are typed
        // alone: the chain is one error, at its first wrong link
        let mut wrong = false;
        for (link, &r) in links.iter().zip(&operands[1..]) {
            let before = self.diags.len();
            lt = if wrong {
                self.check(r, None)
            } else if self.logic {
                self.logic_compare(
                    self.cx.reader.node(self.file, link.key),
                    left,
                    lt,
                    r,
                    &link.op,
                    link.span,
                )
            } else if matches!(link.op.as_str(), "===" | "!==") {
                self.report(
                    Diagnostic::new(
                        codes::LOGICAL_IN_RUNTIME,
                        format!("`{}` is an operator of the logic, not of runtime code", link.op),
                        link.span,
                        "in runtime code",
                    )
                    .note("`===` and `!==` are written in contracts and proofs; at run time, `==` compares values")
                    .help(if link.op == "===" {
                        "write `==`"
                    } else {
                        "write `!=`"
                    }),
                );
                self.check(r, None)
            } else {
                let exp = Exp {
                    ty: lt,
                    why: self.why(left, Reason::Said("this side determines the expected type")),
                };
                let rt = self.check(r, Some(&exp));
                self.comparisons.push((link.key, n.index(), link.span, lt));
                rt
            };
            left = r.span();
            wrong |= self.errors_since(before);
        }
        if self.logic {
            self.mk(super::Kind::Prop)
        } else {
            self.bool()
        }
    }
}
