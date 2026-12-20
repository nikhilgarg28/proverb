//! A short straight-line window can carry previous map results in locals.
//! Require the exact backedge from Counted and account for every assignment
//! on the way to it. In particular an early continue would skip the rotation.
use super::facts::{Counted, word};
use super::fuse::scalar;
use proverb_erase::*;

pub(super) struct Window {
    offsets: Vec<(LocalId, usize)>,
    pub distance: usize,
    pub reads: usize,
}

impl Window {
    pub fn offset(&self, id: LocalId) -> Option<usize> {
        self.offsets
            .iter()
            .find_map(|&(x, k)| (id == x).then_some(k))
    }

    pub fn recognize(p: &Program, c: &Counted<'_>, array: LocalId, len: u64) -> Option<Self> {
        let mut w = Self {
            offsets: vec![(c.index, 0)],
            distance: 0,
            reads: 0,
        };
        let mut first = false;
        for op in &c.ops {
            let Stmt::Assign(dst, v) = op else {
                return None;
            };
            let dst = dst.as_local()?;
            // Offset definitions dominate their reads and remain unchanged.
            if w.offset(dst).is_some() {
                return None;
            }
            scalar(p, v, |x| {
                if let Operand::Read(src) = x
                    && src.root == Root::Local(array)
                {
                    let [Proj::Element(Index::Local(id))] = &src.path[..] else {
                        return None;
                    };
                    let offset = w.offset(*id)?;
                    w.reads += 1;
                    first |= offset == 0;
                    w.distance = w.distance.max(offset);
                }
                Some(x.clone())
            })?;
            if let Value::Prim(Op::Add, Overflow::Proved, Operand::Read(i), k) = v
                && i.as_local() == Some(c.index)
                && let Some(k) = word(k)
            {
                w.offsets.push((dst, k.try_into().ok()?));
            }
        }
        // Bound both the prologue size and the carried state. Even the last
        // iteration's furthest element must belong to the complete producer.
        (first
            && (1..=5).contains(&w.distance)
            && c.limit > 0
            && c.limit.checked_add(w.distance as u64)? <= len)
            .then_some(w)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rolling_requires_a_stable_proved_offset_and_a_complete_window() {
        let index = LocalId(0);
        let slot = LocalId(1);
        let array = LocalId(2);
        let local = |id| Operand::Read(Place::local(id));
        let sample = |id| {
            Operand::Read(Place {
                root: Root::Local(array),
                path: vec![Proj::Element(Index::Local(id))],
            })
        };
        let add = |mode| {
            Stmt::Assign(
                Place::local(slot),
                Value::Prim(
                    Op::Add,
                    mode,
                    local(index),
                    Operand::Integer {
                        bits: 64,
                        signed: false,
                        value: IntegerValue::Unsigned(2),
                    },
                ),
            )
        };
        let use_pair = Stmt::Assign(
            Place::local(LocalId(3)),
            Value::Prim(Op::BitXor, Overflow::Checked, sample(slot), sample(index)),
        );
        let accepts = |ops: &[Stmt], limit| {
            let c = Counted {
                id: StmtId(0),
                index,
                flag: LocalId(4),
                increment: LocalId(5),
                limit,
                ops: ops.iter().collect(),
            };
            Window::recognize(&Program::default(), &c, array, 193).is_some()
        };
        let valid = [add(Overflow::Proved), use_pair.clone()];
        assert!(accepts(&valid, 191));
        assert!(accepts(&valid, 190));
        assert!(!accepts(&valid, 192));
        assert!(!accepts(&valid, u64::MAX));
        assert!(!accepts(&valid, 0));
        for mode in [Overflow::Checked, Overflow::Wrapping] {
            assert!(!accepts(&[add(mode), use_pair.clone()], 191));
        }
        for id in [slot, index] {
            let overwrite = Stmt::Assign(Place::local(id), Value::Use(local(index)));
            assert!(!accepts(
                &[add(Overflow::Proved), overwrite, use_pair.clone()],
                191
            ));
        }
        assert!(!accepts(&[use_pair, add(Overflow::Proved)], 191));
    }
}
