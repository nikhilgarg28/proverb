//! The layout of an enum or a struct whose parts are known only when a shared
//! body runs (`layout.enum`): one function of the program, by the rule of
//! `proverb_target::layout`. `enumLayout` of the Lean `Erase` is the same.
//!
//! It gets the number of variants and a table of `u64` words: room for the
//! result, then for each variant [`HEADER`] words, which start with its number of
//! fields, and [`PART`] words for each field. It writes the result, the header
//! and, in the first word of a field, its offset. A struct is its only variant.

use super::shared::u64_const;
use super::*;

/// The words of a part: the size, the alignment, and [`Spare::ALL`].
pub(super) const PART: usize = crate::ENUM_PART;
/// Each word of the result. The first are a part, which is the enum.
pub(super) mod result {
    /// The offset of the number that says which variant it is.
    pub const AT: usize = 7;
    /// How many bytes it has, or 0.
    pub const BYTES: usize = 8;
    /// The ones of a number of that many bytes, and at most 64.
    pub const MASK: usize = 9;
    /// The number `FIRST` is of the variant `FROM`, and the `COUNT` numbers from
    /// there on are of the variants in order. Any other is of the variant `HELD`.
    pub const FIRST: usize = 10;
    pub const FROM: usize = 11;
    pub const COUNT: usize = 12;
    pub const HELD: usize = 13;
    pub const WORDS: usize = crate::ENUM_RESULT;
}
/// The words in front of the fields of a variant: how many there are, its size,
/// its alignment, where it starts, and its number, in 16 bytes, with the number of
/// bytes to store. The third word comes with the alignment that a struct
/// declares, or 1.
pub(super) const HEADER: usize = crate::ENUM_HEADER;
/// The word of the header that comes with 1 for a struct whose fields lie in
/// the order in which they are declared.
pub(super) const DECLARED: usize = NUMBER;
/// The word of a field that says whether its type has no values. Afterwards it
/// holds where the field lies, plus 1, or 0 while it has no place.
const PLACE: usize = 6;
/// Where the number is in the header.
pub(super) const NUMBER: usize = 4;
pub(super) const NUMBER_BYTES: usize = 6;

/// An expression of `u64`, or of `bool` for a comparison.
#[derive(Clone)]
enum E {
    Var(LocalId),
    Num(u64),
    Op(Op, Box<E>, Box<E>),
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

type Rank = [LocalId; 2];

/// Where the fields of a variant lie ([`Code::arrange`]).
struct Arranged {
    end: LocalId,
    align: LocalId,
    /// The spare values of the field with the most.
    most: Spares,
    /// The alignment of the first field with bytes, or 0.
    lead: LocalId,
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
    /// `body` for the position of each field of the variant whose header is at `h`.
    fn fields(&mut self, h: LocalId, body: impl FnOnce(&mut Self, LocalId)) {
        self.each(word(h, 0), |c, i| {
            let before = mul(Var(i), Num(PART as u64));
            let f = c.hold(add(add(Var(h), Num(HEADER as u64)), before));
            body(c, f);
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
    /// How many values are spare. For a number of 16 bytes it is what is left
    /// over by 2^64.
    fn count(&mut self, s: Spares) -> LocalId {
        let mask = self.mask(Var(s.bytes));
        let n = sub(sub(Var(s.first), Var(s.last)), Num(1));
        self.hold(and(n, Var(mask)))
    }
    /// How many values are spare, as two words to compare one after the other: a
    /// number of 16 bytes has more than any other.
    fn rank(&mut self, s: Spares) -> Rank {
        let wide = self.hold(Num(0));
        self.when(eq(Var(s.bytes), Num(16)), |c| c.set(wide, Num(1)));
        [wide, self.count(s)]
    }
    /// Whether the first of these words that differ is less in `a`, as 1 or 0.
    fn less<const N: usize>(&mut self, a: [LocalId; N], b: [LocalId; N]) -> LocalId {
        let less = self.hold(Num(0));
        let same = self.hold(Num(1));
        for (x, y) in a.into_iter().zip(b) {
            self.when(eq(Var(same), Num(1)), |c| {
                c.when(lt(Var(x), Var(y)), |c| c.set(less, Num(1)));
                c.either(eq(Var(x), Var(y)), |_| {}, |c| c.set(same, Num(0)));
            });
        }
        less
    }
    /// Whether `a` has more spare values than `b`, as 1 or 0.
    fn more(&mut self, a: Spares, b: Spares) -> LocalId {
        let (x, y) = (self.rank(a), self.rank(b));
        self.less(y, x)
    }
    fn spares(&mut self, [at, bytes, first, last]: [E; 4]) -> Spares {
        Spares {
            at: self.hold(at),
            bytes: self.hold(bytes),
            first: self.hold(first),
            last: self.hold(last),
        }
    }
    fn copy(&mut self, to: Spares, from: Spares) {
        self.set(to.at, Var(from.at));
        self.set(to.bytes, Var(from.bytes));
        self.set(to.first, Var(from.first));
        self.set(to.last, Var(from.last));
    }

    /// The spare values of the field at `f`, where `at` is its own place.
    fn of(&mut self, f: LocalId, at: E) -> Spares {
        self.spares([add(at, word(f, 2)), word(f, 3), word(f, 4), word(f, 5)])
    }

    /// Place the fields of the variant at `h` after `start` bytes, which are a tag
    /// or none (`layout.order`). There are two orders, which put the spare values
    /// near the start and near the end, and the second one is taken where it leaves
    /// more bytes on one side of them. Each round takes one order: the first, then
    /// the second if it may be better, then the first again if it was not.
    fn arrange(&mut self, h: LocalId, start: LocalId, declared: LocalId) -> Arranged {
        let align = self.hold(word(h, 2));
        self.max(align, Var(start));
        // the largest alignment and the most spare values of a field
        let top = self.hold(Num(1));
        let big = [self.hold(Num(0)), self.hold(Num(0))];
        self.fields(h, |c, f| {
            c.max(top, word(f, 1));
            let of = c.of(f, Num(0));
            let rank = c.rank(of);
            let more = c.less(big, rank);
            c.when(eq(Var(more), Num(1)), |c| {
                c.set(big[0], Var(rank[0]));
                c.set(big[1], Var(rank[1]));
            });
        });
        self.max(align, Var(top));
        let none = self.hold(Num(0));
        let some = self.less([none, none], big);

        let end = self.hold(Num(0));
        let most = self.spares([Num(0), Num(0), Num(0), Num(0)]);
        let lead = self.hold(Num(0));
        let head = self.hold(Num(0));
        let last = self.hold(Num(0));
        let again = self.hold(Num(1));
        self.each(Num(3), |c, round| {
            c.when(eq(Var(again), Num(1)), |c| {
                c.set(again, Num(0));
                c.set(end, Var(start));
                c.set(lead, Num(0));
                c.set(most.bytes, Num(0));
                let best = [c.hold(Num(0)), c.hold(Num(0))];
                c.fields(h, |c, f| c.put(add(Var(f), Num(PLACE as u64)), Num(0)));
                c.fields(h, |c, _| {
                    let next = c.next(h, start, declared, top, some, big, last);
                    let at = c.hold(up(Var(end), word(next, 1)));
                    c.put(add(Var(next), Num(PLACE as u64)), add(Var(at), Num(1)));
                    c.set(end, add(Var(at), word(next, 0)));
                    c.when(eq(Var(lead), Num(0)), |c| {
                        c.when(lt(Num(0), word(next, 0)), |c| c.set(lead, word(next, 1)));
                    });
                    // of several with the most, the first or the last one
                    let of = c.of(next, Var(at));
                    let rank = c.rank(of);
                    let takes = c.less(best, rank);
                    c.when(eq(Var(last), Num(1)), |c| {
                        let fewer = c.less(rank, best);
                        c.when(eq(Var(fewer), Num(0)), |c| c.set(takes, Num(1)));
                    });
                    c.when(eq(Var(of.bytes), Num(0)), |c| c.set(takes, Num(0)));
                    c.when(eq(Var(takes), Num(1)), |c| {
                        c.set(best[0], Var(rank[0]));
                        c.set(best[1], Var(rank[1]));
                        c.copy(most, of);
                    });
                });
                c.when(eq(Var(round), Num(1)), |c| {
                    c.when(le(Var(most.at), Var(head)), |c| {
                        c.set(last, Num(0));
                        c.set(again, Num(1));
                    });
                });
                c.when(eq(Var(round), Num(0)), |c| {
                    c.when(lt(Num(0), Var(most.bytes)), |c| {
                        let after = add(Var(most.at), Var(most.bytes));
                        let tail = c.hold(sub(up(Var(end), Var(align)), after));
                        c.set(head, Var(most.at));
                        c.when(lt(Num(0), Var(head)), |c| {
                            c.when(lt(Num(0), Var(tail)), |c| {
                                c.max(head, Var(tail));
                                c.set(last, Num(1));
                                c.set(again, Num(1));
                            });
                        });
                    });
                });
            });
        });
        // one without bytes has no alignment of its own (`layout.repr.align`)
        self.when(eq(Var(end), Num(0)), |c| c.set(align, Var(top)));
        Arranged {
            end,
            align,
            most,
            lead,
        }
    }

    /// The first field of the variant at `h` without a place, in the order with
    /// the spare values near the end if `last` is 1 and near the start otherwise.
    #[allow(clippy::too_many_arguments)]
    fn next(
        &mut self,
        h: LocalId,
        start: LocalId,
        declared: LocalId,
        top: LocalId,
        some: LocalId,
        big: Rank,
        last: LocalId,
    ) -> LocalId {
        let next = self.hold(Num(0));
        // what the order goes by, the least first
        let best = [(); 4].map(|()| self.hold(Num(0)));
        self.fields(h, |c, f| {
            c.when(eq(word(f, PLACE), Num(0)), |c| {
                let of = c.of(f, Num(0));
                let [wide, count] = c.rank(of);
                // the largest power of two that divides its size, or its alignment
                let grain = c.hold(and(word(f, 0), sub(Num(0), word(f, 0))));
                c.when(eq(Var(grain), Num(0)), |c| c.set(grain, word(f, 1)));
                let side = c.hold(Var(of.at));
                c.either(
                    eq(Var(last), Num(0)),
                    |c| {
                        c.when(eq(Var(some), Num(1)), |c| {
                            c.when(lt(Var(top), Var(grain)), |c| c.set(grain, Var(top)));
                        });
                    },
                    |c| {
                        // more bytes after them come first
                        c.when(lt(Num(0), Var(of.bytes)), |c| {
                            let after = add(Var(of.at), Var(of.bytes));
                            c.set(side, sub(sub(after, word(f, 0)), Num(1)));
                        });
                        let fewer = c.less([wide, count], big);
                        c.when(eq(Var(fewer), Num(0)), |c| c.set(grain, word(f, 1)));
                    },
                );
                // after a tag the small ones come first
                c.either(
                    eq(Var(start), Num(0)),
                    |c| {
                        c.set(grain, sub(Num(0), Var(grain)));
                        c.when(eq(Var(last), Num(0)), |c| {
                            c.set(wide, sub(Num(1), Var(wide)));
                            c.set(count, sub(Num(u64::MAX), Var(count)));
                        });
                    },
                    |c| c.set(side, Num(0)),
                );
                let key = [grain, wide, count, side];
                let less = c.less(key, best);
                c.when(eq(Var(declared), Num(1)), |c| c.set(less, Num(0)));
                c.when(eq(Var(next), Num(0)), |c| c.set(less, Num(1)));
                c.when(eq(Var(less), Num(1)), |c| {
                    c.set(next, Var(f));
                    for (to, from) in best.into_iter().zip(key) {
                        c.set(to, Var(from));
                    }
                });
            });
        });
        next
    }

    /// The whole function (`Rule::enum`).
    fn layout(&mut self, n: LocalId, integers: &[u64]) {
        let none = || [Num(0), Num(0), Num(0), Num(0)];
        // the largest variant, the last of several
        let held = self.hold(Num(0));
        let size = self.hold(Num(0));
        let spare = self.spares(none());
        let align = self.hold(Num(1));
        // the first and the last variant that can have values
        let low = self.hold(Num(0));
        let high = self.hold(Num(0));
        let never = self.hold(Num(1));
        // the first two and the last two that are there
        let there = self.hold(Num(0));
        let firsts = [self.hold(Num(0)), self.hold(Num(0))];
        let lasts = [self.hold(Num(0)), self.hold(Num(0))];
        // with a number of its own: its bytes, the end of the variants, and the
        // smallest alignment of a variant's first field with bytes
        let start = self.hold(Num(0));
        let stop = self.hold(Num(0));
        let lead = self.hold(Num(u64::MAX));
        // where no variant starts at its own place
        let inside = self.hold(Num(0));
        let (bytes, first, from, count) = (
            self.hold(Num(0)),
            self.hold(Num(0)),
            self.hold(Num(0)),
            self.hold(Num(0)),
        );
        let at = self.hold(Num(0));
        let only = self.hold(Num(0));

        // the fields are placed without a tag, then after one, and then without
        // one again if that is the layout
        let go = self.hold(Num(1));
        self.each(Num(3), |c, phase| {
            c.when(eq(Var(go), Num(1)), |c| {
                let before = c.hold(Num(0));
                c.when(eq(Var(phase), Num(1)), |c| c.set(before, Var(start)));
                c.variants(n, |c, v, h| {
                    let lacks = c.hold(Num(0));
                    let declared = c.hold(Num(0));
                    c.when(eq(Var(phase), Num(0)), |c| {
                        c.fields(h, |c, f| c.max(lacks, word(f, PLACE)));
                        c.set(declared, word(h, DECLARED));
                    });
                    let all = c.arrange(h, before, declared);
                    c.when(eq(Var(phase), Num(1)), |c| {
                        c.max(stop, Var(all.end));
                        c.when(lt(Num(0), Var(all.lead)), |c| {
                            c.when(lt(Var(all.lead), Var(lead)), |c| c.set(lead, Var(all.lead)));
                        });
                    });
                    c.when(eq(Var(phase), Num(0)), |c| {
                        let whole = c.hold(up(Var(all.end), Var(all.align)));
                        c.put(add(Var(h), Num(1)), Var(whole));
                        c.put(add(Var(h), Num(2)), Var(all.align));
                        c.put(add(Var(h), Num(3)), Num(0));
                        c.when(le(Var(size), Var(whole)), |c| {
                            c.set(held, Var(v));
                            c.set(size, Var(whole));
                            c.copy(spare, all.most);
                        });
                        c.max(align, Var(all.align));
                        let is = c.hold(Num(1));
                        c.either(
                            eq(Var(lacks), Num(0)),
                            |c| {
                                c.when(eq(Var(never), Num(1)), |c| c.set(low, Var(v)));
                                c.set(high, Var(v));
                                c.set(never, Num(0));
                            },
                            |c| c.when(eq(Var(all.end), Num(0)), |c| c.set(is, Num(0))),
                        );
                        c.when(eq(Var(is), Num(1)), |c| {
                            c.when(eq(Var(there), Num(0)), |c| c.set(firsts[0], Var(v)));
                            c.when(eq(Var(there), Num(1)), |c| c.set(firsts[1], Var(v)));
                            c.set(lasts[1], Var(lasts[0]));
                            c.set(lasts[0], Var(v));
                            c.set(there, add(Var(there), Num(1)));
                        });
                    });
                });
                c.set(go, Num(0));
                c.when(eq(Var(phase), Num(0)), |c| {
                    c.set(only, Var(firsts[0]));
                    c.when(lt(Num(1), Var(there)), |c| {
                        c.set(go, Num(1));
                        c.set(start, Num(1));
                        c.when(le(Num(256), Var(high)), |c| c.set(start, Num(2)));
                        c.when(le(Num(65536), Var(high)), |c| c.set(start, Num(4)));
                    });
                });
                c.when(eq(Var(phase), Num(1)), |c| {
                    let al = c.hold(Var(align));
                    c.max(al, Var(start));
                    let wide = c.hold(Var(start));
                    for bytes in integers {
                        c.when(eq(Var(lead), Num(*bytes)), |c| c.max(wide, Var(lead)));
                    }
                    let own = c.spares([Num(0), Var(wide), Var(low), Var(high)]);
                    let whole = c.hold(up(Var(stop), Var(al)));

                    // or in the spare values of the largest variant
                    let of = c.hold(Var(firsts[0]));
                    c.when(eq(Var(of), Var(held)), |c| c.set(of, Var(firsts[1])));
                    let to = c.hold(Var(lasts[0]));
                    c.when(eq(Var(to), Var(held)), |c| c.set(to, Var(lasts[1])));
                    let others = c.hold(add(sub(Var(to), Var(of)), Num(1)));
                    let within = c.hold(up(Var(size), Var(align)));
                    let spares = c.count(spare);
                    c.when(le(Var(others), Var(spares)), |c| {
                        c.set(inside, Num(1));
                        c.variants(n, |c, v, h| {
                            c.either(
                                eq(Var(v), Var(held)),
                                |_| {},
                                |c| {
                                    c.when(lt(Var(spare.at), word(h, 1)), |c| {
                                        let after = add(Var(spare.at), Var(spare.bytes));
                                        let moved = c.hold(up(after, word(h, 2)));
                                        c.put(add(Var(h), Num(3)), Var(moved));
                                        let end = add(Var(moved), word(h, 1));
                                        c.when(lt(Var(within), end), |c| {
                                            c.set(inside, Num(0));
                                        });
                                    });
                                },
                            );
                        });
                        let (number, left) = c.take(spare, others);
                        let more = c.more(left, own);
                        c.when(lt(Var(whole), Var(within)), |c| c.set(inside, Num(0)));
                        c.when(eq(Var(whole), Var(within)), |c| {
                            c.when(eq(Var(more), Num(0)), |c| c.set(inside, Num(0)));
                        });
                        c.when(eq(Var(inside), Num(1)), |c| {
                            c.set(go, Num(1));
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
                        c.set(bytes, Var(wide));
                        c.set(count, Var(n));
                        c.set(only, Var(n));
                        c.set(size, Var(whole));
                        c.set(align, Var(al));
                        c.copy(spare, own);
                    });
                });
            });
        });

        self.variants(n, |c, v, h| {
            let moved = c.hold(Num(0));
            c.when(eq(Var(inside), Num(1)), |c| c.set(moved, word(h, 3)));
            c.fields(h, |c, f| {
                let at = sub(add(word(f, PLACE), Var(moved)), Num(1));
                c.put(Var(f), at);
            });
            let number = c.hold(sub(add(Var(first), Var(v)), Var(from)));
            let sign = op(Op::Shr, Var(number), Num(63));
            let sign = c.hold(sub(Num(0), sign));
            let halves = match c.fx.big_endian() {
                true => [sign, number],
                false => [number, sign],
            };
            for (i, x) in halves.into_iter().enumerate() {
                c.put(add(Var(h), Num((NUMBER + i) as u64)), Var(x));
            }
            let stored = c.hold(Var(bytes));
            c.when(eq(Var(v), Var(only)), |c| c.set(stored, Num(0)));
            c.put(add(Var(h), Num(NUMBER_BYTES as u64)), Var(stored));
        });
        let mask = self.mask(Var(bytes));
        let words = [
            size,
            align,
            spare.at,
            spare.bytes,
            spare.first,
            spare.last,
            never,
            at,
            bytes,
            mask,
            first,
            from,
            count,
            only,
        ];
        for (i, x) in words.into_iter().enumerate() {
            self.put(Num(i as u64), Var(x));
        }
    }

    /// The first of `n` spare numbers in a row, and what is left (`Spare::take`).
    fn take(&mut self, s: Spares, n: LocalId) -> (LocalId, Spares) {
        let mask = self.mask(Var(s.bytes));
        let before = self.hold(and(sub(Var(s.first), Var(n)), Var(mask)));
        let after = self.hold(and(add(Var(s.last), Num(1)), Var(mask)));
        let end = self.hold(and(add(Var(s.last), Var(n)), Var(mask)));
        let front = self.hold(Num(0));
        self.when(le(Var(s.first), Var(s.last)), |c| {
            c.either(
                le(Var(s.first), sub(Var(mask), Var(s.last))),
                |c| c.when(le(Var(n), Var(s.first)), |c| c.set(front, Num(1))),
                |c| {
                    c.when(le(Num(1), Var(end)), |c| {
                        c.when(le(Var(end), Var(s.last)), |c| c.set(front, Num(1)));
                    });
                },
            );
        });
        self.when(eq(Var(n), Num(1)), |c| {
            // all but the numbers 0 and 1
            let other = c.hold(Num(1));
            c.when(eq(Var(s.first), Num(0)), |c| {
                c.when(eq(Var(s.last), Num(1)), |c| c.set(other, Num(0)));
            });
            c.when(eq(Var(other), Num(1)), |c| {
                let (x, y) = (c.far(before, mask), c.far(after, mask));
                c.set(front, Num(0));
                c.when(le(Var(x), Var(y)), |c| c.set(front, Num(1)));
            });
        });
        let number = self.hold(Var(after));
        let left = self.spares([Var(s.at), Var(s.bytes), Var(s.first), Var(end)]);
        self.when(eq(Var(front), Num(1)), |c| {
            c.set(number, Var(before));
            c.set(left.first, Var(before));
            c.set(left.last, Var(s.last));
        });
        (number, left)
    }
    /// How far a number is from 0, as a signed one.
    fn far(&mut self, x: LocalId, mask: LocalId) -> LocalId {
        let far = self.hold(Var(x));
        let back = self.hold(add(sub(Var(mask), Var(x)), Num(1)));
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
