//! The layout of an enum or a struct whose parts are known only when a shared
//! body runs (`layout.enum`): one function of the program, by the rule of
//! `proverb_target::layout`. `enumLayout` of the Lean `Erase` is the same.
//!
//! It gets the number of variants and a table of `u64` words: room for the
//! result, then for each variant [`HEADER`] words, which start with its number of
//! fields, and [`PART`] words for each field. It writes the result, the header
//! and, in the first word of a field, its offset.

use super::shared::u64_const;
use super::*;

/// The words of a part: the size, the alignment, and [`Spare::ALL`].
pub(super) const PART: usize = crate::ENUM_PART;
/// Each word of the result. The first are a part, which is the enum.
pub(super) mod result {
    /// The offset of the number that says which variant it is.
    pub const AT: usize = 9;
    /// How many bytes it has, or 0.
    pub const BYTES: usize = 10;
    /// The ones of a number of that many bytes, and at most 64.
    pub const MASK: usize = 11;
    /// The number `FIRST` is of the variant `FROM`, and the `COUNT` numbers from
    /// there on are of the variants in order. Any other is of the variant `HELD`.
    pub const FIRST: usize = 12;
    pub const FIRST_HIGH: usize = 13;
    pub const FROM: usize = 14;
    pub const COUNT: usize = 15;
    pub const HELD: usize = 16;
    pub const WORDS: usize = crate::ENUM_RESULT;
}
/// The words in front of the fields of a variant: how many there are, its size,
/// its alignment, where it starts, and its number, in 16 bytes, with the number of
/// bytes to store.
pub(super) const HEADER: usize = crate::ENUM_HEADER;
/// Where the number is in the header.
pub(super) const NUMBER: usize = 4;
pub(super) const NUMBER_BYTES: usize = 6;

/// Word arithmetic for table positions, full-width arithmetic for spare
/// ranges, and booleans for comparisons.
#[derive(Clone)]
enum E {
    Var(LocalId),
    Num(u64),
    Op(Op, Box<E>, Box<E>),
    Wide(Op, Box<E>, Box<E>),
    Convert(u32, Box<E>),
    /// The word at this position of the table.
    Word(Box<E>),
}
use E::{Num, Var};

fn op(op: Op, a: E, b: E) -> E {
    E::Op(op, Box::new(a), Box::new(b))
}
fn add(a: E, b: E) -> E {
    op(Op::Add, a, b)
}
fn sub(a: E, b: E) -> E {
    op(Op::Sub, a, b)
}
fn mul(a: E, b: E) -> E {
    op(Op::Mul, a, b)
}
fn and(a: E, b: E) -> E {
    op(Op::BitAnd, a, b)
}
fn eq(a: E, b: E) -> E {
    op(Op::Eq, a, b)
}
fn lt(a: E, b: E) -> E {
    op(Op::Lt, a, b)
}
fn le(a: E, b: E) -> E {
    op(Op::Le, a, b)
}
fn word(base: LocalId, i: usize) -> E {
    E::Word(Box::new(add(Var(base), Num(i as u64))))
}
fn wide(x: E) -> E {
    E::Convert(128, Box::new(x))
}
fn low(x: LocalId) -> E {
    E::Convert(64, Box::new(Var(x)))
}
fn high(x: LocalId) -> E {
    E::Convert(64, Box::new(full(Op::Shr, Var(x), Num(64))))
}
fn full(op: Op, a: E, b: E) -> E {
    E::Wide(op, Box::new(a), Box::new(b))
}
fn pair(lo: E, hi: E) -> E {
    full(Op::Add, wide(lo), full(Op::Shl, wide(hi), Num(64)))
}
/// `n` rounded up to a multiple of `a`, a power of two.
fn up(n: E, a: E) -> E {
    and(sub(add(n, a.clone()), Num(1)), sub(Num(0), a))
}

/// The spare values of a type in variables: where, how many bytes, and the
/// first and the last number.
#[derive(Clone, Copy)]
struct Spares {
    at: LocalId,
    bytes: LocalId,
    first: LocalId,
    last: LocalId,
}

struct Code<'f, 'a, 'p> {
    fx: &'f mut Fx<'a, 'p>,
    table: LocalId,
    labels: usize,
    /// The statements of the block being made.
    out: Vec<StmtId>,
}

impl Code<'_, '_, '_> {
    fn emit(&mut self, s: Stmt) {
        let id = self.fx.emit(s);
        self.out.push(id);
    }
    fn var(&mut self) -> LocalId {
        self.fx.temp(RTy::int(64, false))
    }
    fn eval(&mut self, e: E) -> Operand {
        match e {
            Var(x) => Operand::Read(Place::local(x)),
            Num(n) => u64_const(n),
            E::Convert(bits, value) => {
                let src = self.eval(*value);
                let ty = RTy::int(bits, false);
                let (id, to) = (self.fx.type_id(ty), self.fx.temp(ty));
                self.emit(Stmt::Assign(
                    Place::local(to),
                    Value::Convert(Overflow::Wrapping, src, id),
                ));
                Operand::Read(Place::local(to))
            }
            E::Wide(op, a, b) => {
                let (a, b) = (self.eval(*a), self.eval(*b));
                let to = self.fx.temp(RTy::int(128, false));
                let mode = if op == Op::BitAnd {
                    Overflow::Checked
                } else {
                    Overflow::Wrapping
                };
                self.emit(Stmt::Assign(Place::local(to), Value::Prim(op, mode, a, b)));
                Operand::Read(Place::local(to))
            }
            E::Op(op, a, b) => {
                let (a, b) = (self.eval(*a), self.eval(*b));
                let (to, mode) = match op.is_comparison() {
                    true => (self.fx.temp(RTy::bool()), Overflow::Checked),
                    false if op == Op::BitAnd => (self.var(), Overflow::Checked),
                    false => (self.var(), Overflow::Wrapping),
                };
                self.emit(Stmt::Assign(Place::local(to), Value::Prim(op, mode, a, b)));
                Operand::Read(Place::local(to))
            }
            E::Word(at) => {
                let (at, to) = (self.address(*at), self.var());
                let word = Value::Use(Operand::Read(Place::local(at).deref()));
                self.emit(Stmt::Assign(Place::local(to), word));
                Operand::Read(Place::local(to))
            }
        }
    }
    fn address(&mut self, at: E) -> LocalId {
        let bytes = self.eval(mul(at, Num(8)));
        let bytes = match self.fx.cx.target.pointer_width.bits() {
            64 => bytes,
            _ => {
                let usize = self.fx.cx.usize_rty();
                let (ty, to) = (self.fx.type_id(usize), self.fx.temp(usize));
                let convert = Value::Convert(Overflow::Wrapping, bytes, ty);
                self.emit(Stmt::Assign(Place::local(to), convert));
                Operand::Read(Place::local(to))
            }
        };
        let to = self.fx.temp(RTy::ptr(RTy::int(64, false)));
        let table = Operand::Read(Place::local(self.table));
        self.emit(Stmt::Assign(Place::local(to), Value::Offset(table, bytes)));
        to
    }
    fn set(&mut self, x: LocalId, e: E) {
        let v = self.eval(e);
        self.emit(Stmt::Assign(Place::local(x), Value::Use(v)));
    }
    fn hold(&mut self, e: E) -> LocalId {
        let x = self.var();
        self.set(x, e);
        x
    }
    fn put(&mut self, at: E, e: E) {
        let (v, at) = (self.eval(e), self.address(at));
        self.emit(Stmt::Assign(Place::local(at).deref(), Value::Use(v)));
    }
    fn block(&mut self, body: impl FnOnce(&mut Self)) -> StmtId {
        let outer = std::mem::take(&mut self.out);
        body(self);
        let all = std::mem::replace(&mut self.out, outer);
        self.fx.emit(Stmt::Block(all))
    }
    fn either(&mut self, c: E, yes: impl FnOnce(&mut Self), no: impl FnOnce(&mut Self)) {
        let c = self.eval(c);
        let (yes, no) = (self.block(yes), self.block(no));
        self.emit(Stmt::If(c, yes, no));
    }
    fn when(&mut self, c: E, yes: impl FnOnce(&mut Self)) {
        self.either(c, yes, |_| {});
    }
    /// `body` for each number below `n`.
    fn each(&mut self, n: E, body: impl FnOnce(&mut Self, LocalId)) {
        let label = self.labels;
        self.labels += 1;
        let i = self.hold(Num(0));
        let body = self.block(|c| {
            c.when(eq(Var(i), n), |c| c.emit(Stmt::Break(label)));
            body(c, i);
            c.set(i, add(Var(i), Num(1)));
        });
        self.emit(Stmt::Loop(label, body));
    }
    /// `body` for each variant, with its position and that of its header.
    fn variants(&mut self, n: LocalId, body: impl FnOnce(&mut Self, LocalId, LocalId)) {
        let h = self.hold(Num(result::WORDS as u64));
        self.each(Var(n), |c, v| {
            body(c, v, h);
            let fields = mul(word(h, 0), Num(PART as u64));
            c.set(h, add(add(Var(h), Num(HEADER as u64)), fields));
        });
    }
    /// Place the fields of a variant from `end` on, which becomes their end.
    /// `body` gets the position and the offset of each field.
    fn place(&mut self, h: LocalId, end: LocalId, body: impl Fn(&mut Self, LocalId, LocalId)) {
        self.each(word(h, 0), |c, i| {
            let f = add(
                add(Var(h), Num(HEADER as u64)),
                mul(Var(i), Num(PART as u64)),
            );
            let f = c.hold(f);
            let at = c.hold(up(Var(end), word(f, 1)));
            c.set(end, add(Var(at), word(f, 0)));
            body(c, f, at);
        });
    }
    fn max(&mut self, x: LocalId, e: E) {
        let e = self.hold(e);
        self.when(lt(Var(x), Var(e)), |c| c.set(x, Var(e)));
    }
    /// The ones of a number of this many bytes, and at most 64.
    fn mask(&mut self, bytes: E) -> LocalId {
        let bytes = self.hold(bytes);
        let to = self.hold(Num(u64::MAX));
        self.when(lt(Var(bytes), Num(8)), |c| {
            let one = op(Op::Shl, Num(1), mul(Var(bytes), Num(8)));
            c.set(to, sub(one, Num(1)));
        });
        to
    }
    fn number(&mut self, e: E) -> LocalId {
        let x = self.fx.temp(RTy::int(128, false));
        self.set(x, e);
        x
    }
    fn number_mask(&mut self, bytes: LocalId) -> LocalId {
        let low = self.mask(Var(bytes));
        let mask = self.number(wide(Var(low)));
        self.when(eq(Var(bytes), Num(16)), |c| {
            c.set(mask, full(Op::Sub, wide(Num(0)), wide(Num(1))));
        });
        mask
    }
    fn count(&mut self, s: Spares) -> LocalId {
        let mask = self.number_mask(s.bytes);
        let gap = full(Op::Sub, Var(s.first), Var(s.last));
        let n = full(Op::Sub, gap, wide(Num(1)));
        self.number(full(Op::BitAnd, n, Var(mask)))
    }
    fn more(&mut self, a: Spares, b: Spares) -> LocalId {
        let (x, y) = (self.count(a), self.count(b));
        let more = self.hold(Num(0));
        self.when(lt(Var(y), Var(x)), |c| c.set(more, Num(1)));
        more
    }
    fn spares(&mut self, [at, bytes, first, last]: [E; 4]) -> Spares {
        Spares {
            at: self.hold(at),
            bytes: self.hold(bytes),
            first: self.number(first),
            last: self.number(last),
        }
    }
    fn copy(&mut self, to: Spares, from: Spares) {
        self.set(to.at, Var(from.at));
        self.set(to.bytes, Var(from.bytes));
        self.set(to.first, Var(from.first));
        self.set(to.last, Var(from.last));
    }

    /// The whole function (`Rule::enum`).
    fn layout(&mut self, n: LocalId, integers: &[u64]) {
        let none = || [Num(0), Num(0), wide(Num(0)), wide(Num(0))];
        // the largest variant, the last of several
        let held = self.hold(Num(0));
        let size = self.hold(Num(0));
        let spare = self.spares(none());
        let align = self.hold(Num(1));
        // the smallest alignment of a variant's first field with bytes
        let lead = self.hold(Num(u64::MAX));
        // the first and the last variant that can have values
        let tag_low = self.hold(Num(0));
        let tag_high = self.hold(Num(0));
        let never = self.hold(Num(1));
        // the first two and the last two that are there
        let there = self.hold(Num(0));
        let firsts = [self.hold(Num(0)), self.hold(Num(0))];
        let lasts = [self.hold(Num(0)), self.hold(Num(0))];
        self.variants(n, |c, v, h| {
            let end = c.hold(Num(0));
            let most = c.spares(none());
            let (al, first, lacks) = (c.hold(Num(1)), c.hold(Num(0)), c.hold(Num(0)));
            c.place(h, end, |c, f, at| {
                let of = c.spares([
                    add(Var(at), word(f, 2)),
                    word(f, 3),
                    pair(word(f, 4), word(f, 6)),
                    pair(word(f, 5), word(f, 7)),
                ]);
                let more = c.more(of, most);
                c.when(eq(Var(more), Num(1)), |c| c.copy(most, of));
                c.max(al, word(f, 1));
                c.max(lacks, word(f, 8));
                c.when(eq(Var(first), Num(0)), |c| {
                    c.when(lt(Num(0), word(f, 0)), |c| c.set(first, word(f, 1)));
                });
            });
            let whole = c.hold(up(Var(end), Var(al)));
            c.put(add(Var(h), Num(1)), Var(whole));
            c.put(add(Var(h), Num(2)), Var(al));
            c.when(le(Var(size), Var(whole)), |c| {
                c.set(held, Var(v));
                c.set(size, Var(whole));
                c.copy(spare, most);
            });
            c.max(align, Var(al));
            c.when(lt(Num(0), Var(first)), |c| {
                c.when(lt(Var(first), Var(lead)), |c| c.set(lead, Var(first)));
            });
            let is = c.hold(Num(1));
            c.either(
                eq(Var(lacks), Num(0)),
                |c| {
                    c.when(eq(Var(never), Num(1)), |c| c.set(tag_low, Var(v)));
                    c.set(tag_high, Var(v));
                    c.set(never, Num(0));
                },
                |c| c.when(eq(Var(end), Num(0)), |c| c.set(is, Num(0))),
            );
            c.when(eq(Var(is), Num(1)), |c| {
                c.when(eq(Var(there), Num(0)), |c| c.set(firsts[0], Var(v)));
                c.when(eq(Var(there), Num(1)), |c| c.set(firsts[1], Var(v)));
                c.set(lasts[1], Var(lasts[0]));
                c.set(lasts[0], Var(v));
                c.set(there, add(Var(there), Num(1)));
            });
        });

        // where no variant starts at its own place
        let start = self.hold(Num(0));
        let inside = self.hold(Num(0));
        let (bytes, first, from, count) = (
            self.hold(Num(0)),
            self.number(wide(Num(0))),
            self.hold(Num(0)),
            self.hold(Num(0)),
        );
        let at = self.hold(Num(0));
        let only = self.hold(Var(firsts[0]));
        self.when(lt(Num(1), Var(there)), |c| {
            // with a number of its own
            c.set(start, Num(1));
            c.when(le(Num(256), Var(tag_high)), |c| c.set(start, Num(2)));
            c.when(le(Num(65536), Var(tag_high)), |c| c.set(start, Num(4)));
            let end = c.hold(Num(0));
            c.variants(n, |c, _, h| {
                let all = c.hold(Var(start));
                c.place(h, all, |_, _, _| {});
                c.max(end, Var(all));
            });
            let al = c.hold(Var(align));
            c.max(al, Var(start));
            let tag_wide = c.hold(Var(start));
            for bytes in integers {
                c.when(eq(Var(lead), Num(*bytes)), |c| c.max(tag_wide, Var(lead)));
            }
            let own = c.spares([
                Num(0),
                Var(tag_wide),
                pair(Var(tag_low), Num(0)),
                pair(Var(tag_high), Num(0)),
            ]);
            let whole = c.hold(up(Var(end), Var(al)));

            // or in the spare values of the largest variant
            let of = c.hold(Var(firsts[0]));
            c.when(eq(Var(of), Var(held)), |c| c.set(of, Var(firsts[1])));
            let to = c.hold(Var(lasts[0]));
            c.when(eq(Var(to), Var(held)), |c| c.set(to, Var(lasts[1])));
            let others = c.hold(add(sub(Var(to), Var(of)), Num(1)));
            let within = c.hold(up(Var(size), Var(align)));
            let spares = c.count(spare);
            c.when(le(pair(Var(others), Num(0)), Var(spares)), |c| {
                c.set(inside, Num(1));
                c.variants(n, |c, v, h| {
                    let moved = c.hold(Num(0));
                    c.either(
                        eq(Var(v), Var(held)),
                        |_| {},
                        |c| {
                            c.when(lt(Var(spare.at), word(h, 1)), |c| {
                                let after = add(Var(spare.at), Var(spare.bytes));
                                c.set(moved, up(after, word(h, 2)));
                                c.when(lt(Var(within), add(Var(moved), word(h, 1))), |c| {
                                    c.set(inside, Num(0));
                                });
                            });
                        },
                    );
                    c.put(add(Var(h), Num(3)), Var(moved));
                });
                let (number, left) = c.take(spare, others);
                let more = c.more(left, own);
                c.when(lt(Var(whole), Var(within)), |c| c.set(inside, Num(0)));
                c.when(eq(Var(whole), Var(within)), |c| {
                    c.when(eq(Var(more), Num(0)), |c| c.set(inside, Num(0)));
                });
                c.when(eq(Var(inside), Num(1)), |c| {
                    c.set(at, Var(spare.at));
                    c.set(bytes, Var(spare.bytes));
                    c.set(first, Var(number));
                    c.set(from, Var(of));
                    c.set(count, Var(others));
                    c.set(only, Var(held));
                    c.set(size, Var(within));
                    c.copy(spare, left);
                });
            });
            c.when(eq(Var(inside), Num(0)), |c| {
                c.set(bytes, Var(tag_wide));
                c.set(count, Var(n));
                c.set(only, Var(n));
                c.set(size, Var(whole));
                c.set(align, Var(al));
                c.copy(spare, own);
            });
        });

        self.variants(n, |c, v, h| {
            c.when(eq(Var(inside), Num(0)), |c| {
                c.put(add(Var(h), Num(3)), Var(start));
            });
            let end = c.hold(word(h, 3));
            c.place(h, end, |c, f, at| c.put(Var(f), Var(at)));
            let delta = full(Op::Sub, wide(Var(v)), wide(Var(from)));
            let number = c.number(full(Op::Add, Var(first), delta));
            let halves = match c.fx.big_endian() {
                true => [high(number), low(number)],
                false => [low(number), high(number)],
            };
            for (i, x) in halves.into_iter().enumerate() {
                c.put(add(Var(h), Num((NUMBER + i) as u64)), x);
            }
            let stored = c.hold(Var(bytes));
            c.when(eq(Var(v), Var(only)), |c| c.set(stored, Num(0)));
            c.put(add(Var(h), Num(NUMBER_BYTES as u64)), Var(stored));
        });
        let mask = self.mask(Var(bytes));
        let words = [
            Var(size),
            Var(align),
            Var(spare.at),
            Var(spare.bytes),
            low(spare.first),
            low(spare.last),
            high(spare.first),
            high(spare.last),
            Var(never),
            Var(at),
            Var(bytes),
            Var(mask),
            low(first),
            high(first),
            Var(from),
            Var(count),
            Var(only),
        ];
        for (i, x) in words.into_iter().enumerate() {
            self.put(Num(i as u64), x);
        }
    }

    /// The first of `n` spare numbers in a row, and what is left (`Spare::take`).
    fn take(&mut self, s: Spares, n: LocalId) -> (LocalId, Spares) {
        let mask = self.number_mask(s.bytes);
        let masked = |e| full(Op::BitAnd, e, Var(mask));
        let before = self.number(masked(full(Op::Sub, Var(s.first), wide(Var(n)))));
        let after = self.number(masked(full(Op::Add, Var(s.last), wide(Num(1)))));
        let end = self.number(masked(full(Op::Add, Var(s.last), wide(Var(n)))));
        let front = self.hold(Num(0));
        self.when(le(Var(s.first), Var(s.last)), |c| {
            c.either(
                le(Var(s.first), full(Op::Sub, Var(mask), Var(s.last))),
                |c| c.when(le(wide(Var(n)), Var(s.first)), |c| c.set(front, Num(1))),
                |c| {
                    c.when(le(wide(Num(1)), Var(end)), |c| {
                        c.when(le(Var(end), Var(s.last)), |c| c.set(front, Num(1)));
                    });
                },
            );
        });
        self.when(eq(Var(n), Num(1)), |c| {
            let other = c.hold(Num(1));
            c.when(eq(Var(s.first), wide(Num(0))), |c| {
                c.when(eq(Var(s.last), wide(Num(1))), |c| c.set(other, Num(0)));
            });
            c.when(eq(Var(other), Num(1)), |c| {
                let (x, y) = (c.far(before, mask), c.far(after, mask));
                c.set(front, Num(0));
                c.when(le(Var(x), Var(y)), |c| c.set(front, Num(1)));
            });
        });
        let number = self.number(Var(after));
        let left = self.spares([Var(s.at), Var(s.bytes), Var(s.first), Var(end)]);
        self.when(eq(Var(front), Num(1)), |c| {
            c.set(number, Var(before));
            c.set(left.first, Var(before));
            c.set(left.last, Var(s.last));
        });
        (number, left)
    }
    fn far(&mut self, x: LocalId, mask: LocalId) -> LocalId {
        let far = self.number(Var(x));
        let back = self.number(full(
            Op::Add,
            full(Op::Sub, Var(mask), Var(x)),
            wide(Num(1)),
        ));
        self.when(lt(Var(back), Var(far)), |c| c.set(far, Var(back)));
        far
    }
}

pub(crate) fn lower(cx: &Cx<'_>, inst: &Instance) -> Lowered {
    let mut fx = Fx::new(cx, vec![]);
    let n = fx.new_local("variants", RTy::int(64, false));
    let table = fx.new_local("table", shared::byte_ptr());
    let params = [n, table]
        .into_iter()
        .map(|local| Param {
            local,
            mode: Mode::Value,
            limits: None,
            apart: true,
        })
        .collect();
    let result = fx.type_id(RTy::unit());
    // the sizes of the integers that are aligned to them
    let sizes = [2, 4, 8, 16].into_iter();
    let integers: Vec<_> = (sizes.filter(|n| cx.p.scalar_align.int(8 * n) == *n))
        .map(u64::from)
        .collect();
    let mut code = Code {
        fx: &mut fx,
        table,
        labels: 0,
        out: vec![],
    };
    code.layout(n, &integers);
    code.emit(Stmt::Return(Operand::Unit));
    let all = code.out;
    let body = fx.emit(Stmt::Block(all));
    fx.finish(
        instance_name(inst),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    )
}
