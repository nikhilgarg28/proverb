//! What the proof fields of a struct say of its numbers, as the core has it
//! (`core.check.spare`, `Kernel.Condition`).

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};

use super::terms::mk;
use proverb_target::layout::{Bound, Compare, Spare, conditioned};

use super::kernel::{apps, c};
use super::{Integer, Len, Name, StructDecl, Tm, Ty};
use proverb_store::terms::Store;

/// An operator in a bound (`layout.spare.read`), on `Int`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BoundOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
}

/// A bound of a number in a struct, as it was written. A constant stands in
/// it as its value.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum NumBound {
    Lit {
        n: Integer,
    },
    Param {
        name: Name,
    },
    Neg {
        a: Box<NumBound>,
    },
    Op {
        o: BoundOp,
        a: Box<NumBound>,
        b: Box<NumBound>,
    },
}

/// The variable of the struct's snapshot in the proof of a condition. No
/// source name has this form.
pub const SNAPSHOT: &str = "%s";

/// A condition that a field meets in every value of its struct: the field's
/// number compared with the bound. `proof` proves it over the struct's
/// parameters and its snapshot [`SNAPSHOT`]. For a field whose declared type is a
/// type parameter, `given` is the struct at an integer type for that parameter,
/// and the condition counts only there.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Condition {
    pub field: String,
    pub given: Option<Ty>,
    #[serde(with = "compare")]
    pub compare: Compare,
    pub bound: NumBound,
    pub proof: Tm,
}

mod compare {
    use super::Compare;
    use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};

    const NAMES: [(Compare, &str); 6] = [
        (Compare::Lt, "lt"),
        (Compare::Le, "le"),
        (Compare::Gt, "gt"),
        (Compare::Ge, "ge"),
        (Compare::Eq, "eq"),
        (Compare::Ne, "ne"),
    ];

    pub fn serialize<S: Serializer>(c: &Compare, s: S) -> Result<S::Ok, S::Error> {
        let name = NAMES.iter().find(|(d, _)| d == c).expect("each has a name");
        name.1.serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Compare, D::Error> {
        let name = String::deserialize(d)?;
        let found = NAMES.iter().find(|(_, n)| *n == name);
        found
            .map(|(c, _)| *c)
            .ok_or_else(|| D::Error::custom(format!("no comparison {name}")))
    }
}

/// A number, or nothing where it is over the limit of `layout.spare.read`.
fn within(n: BigInt) -> Option<BigInt> {
    (n.magnitude().bits() <= 128 || *n.magnitude() == num_bigint::BigUint::from(1u8) << 128)
        .then_some(n)
}

impl NumBound {
    /// The bound as a `Nat`, where nothing in it can be below 0.
    fn nat_term(&self, st: &mut Store) -> Option<Tm> {
        Some(match self {
            Self::Lit { n } => {
                let n = n.to_u128()?;
                mk::nat(st, n)
            }
            Self::Param { name } => mk::var(st, name),
            Self::Neg { .. } => return None,
            Self::Op { o, a, b } => {
                let f = match o {
                    BoundOp::Add => "Nat.add",
                    BoundOp::Mul => "Nat.mul",
                    BoundOp::Div => "Nat.div",
                    BoundOp::Rem => "Nat.mod",
                    BoundOp::Shl => "shl",
                    BoundOp::Sub => return None,
                };
                let (a, b) = (a.nat_term(st)?, b.nat_term(st)?);
                let f = c(st, f, &[]);
                apps(st, f, [a, b])
            }
        })
    }

    /// The bound as an `Int`. The count of a shift is a `Nat`.
    fn term(&self, st: &mut Store) -> Option<Tm> {
        let of_nat = |st: &mut Store, n| {
            let f = c(st, "Int.ofNat", &[]);
            apps(st, f, [n])
        };
        Some(match self {
            Self::Lit { n } => {
                let (f, n) = match n.is_negative() {
                    true => ("Int.negSucc", n.magnitude() - 1),
                    false => ("Int.ofNat", n.magnitude()),
                };
                let (f, n) = (c(st, f, &[]), mk::nat(st, n));
                apps(st, f, [n])
            }
            Self::Param { name } => {
                let x = mk::var(st, name);
                of_nat(st, x)
            }
            Self::Neg { a } => {
                let a = a.term(st)?;
                let f = c(st, "Int.neg", &[]);
                apps(st, f, [a])
            }
            Self::Op { o, a, b } => {
                let a = a.term(st)?;
                let (f, b) = match o {
                    BoundOp::Shl => {
                        let b = b.nat_term(st)?;
                        let pow = c(st, "pow2", &[]);
                        let b = apps(st, pow, [b]);
                        ("Int.mul", of_nat(st, b))
                    }
                    BoundOp::Add => ("Int.add", b.term(st)?),
                    BoundOp::Sub => ("Int.sub", b.term(st)?),
                    BoundOp::Mul => ("Int.mul", b.term(st)?),
                    BoundOp::Div => ("Int.tdiv", b.term(st)?),
                    BoundOp::Rem => ("Int.tmod", b.term(st)?),
                };
                let f = c(st, f, &[]);
                apps(st, f, [a, b])
            }
        })
    }

    /// What the bound comes to with these const arguments: `None` where one
    /// isn't known, and `Some(None)` where a part is over the limit of
    /// `layout.spare.read`, so that the condition is ignored.
    fn value(&self, known: &dyn Fn(&str) -> Option<u64>) -> Option<Option<BigInt>> {
        Some(match self {
            Self::Lit { n } => {
                let magnitude = BigInt::from(n.magnitude());
                Some(if n.is_negative() {
                    -magnitude
                } else {
                    magnitude
                })
            }
            Self::Param { name } => Some(known(name)?.into()),
            Self::Neg { a } => a.value(known)?.map(|a| -a),
            Self::Op { o, a, b } => {
                let (Some(a), Some(b)) = (a.value(known)?, b.value(known)?) else {
                    return Some(None);
                };
                match o {
                    BoundOp::Add => within(a + b),
                    BoundOp::Sub => within(a - b),
                    BoundOp::Mul => within(a * b),
                    // as the operators on `Int` do (`logic.ops.total`)
                    BoundOp::Div if b.is_zero() => Some(b),
                    BoundOp::Div => Some(a / b),
                    BoundOp::Rem if b.is_zero() => Some(a),
                    BoundOp::Rem => Some(a % b),
                    BoundOp::Shl => match b.to_u32() {
                        Some(b @ ..=128) => within(a << b),
                        _ => None,
                    },
                }
            }
        })
    }
}

impl Condition {
    /// What `proof` proves, of the field's number `x` as an `Int`.
    pub fn prop(&self, st: &mut Store, x: Tm) -> Option<Tm> {
        let b = self.bound.term(st)?;
        let (f, l, r) = match self.compare {
            Compare::Lt => ("Int.lt", x, b),
            Compare::Le => ("Int.le", x, b),
            Compare::Gt => ("Int.lt", b, x),
            Compare::Ge => ("Int.le", b, x),
            Compare::Eq | Compare::Ne => {
                let int = c(st, "Int", &[]);
                let f = c(st, "Eq", &[1]);
                let same = apps(st, f, [int, x, b]);
                if self.compare == Compare::Eq {
                    return Some(same);
                }
                let no = c(st, "False", &[]);
                return Some(mk::pi(st, same, no));
            }
        };
        let f = c(st, f, &[]);
        Some(apps(st, f, [l, r]))
    }
}

impl StructDecl {
    /// The type of the field that the condition `k` is on, where `k` counts.
    pub fn number_type<'t>(&'t self, k: &'t Condition) -> Option<&'t Ty> {
        let (_, t) = self.fields.iter().find(|(f, _)| *f == k.field)?;
        let Some(given) = &k.given else {
            return Some(t);
        };
        let (Ty::Param { name }, Ty::Named { args, .. }) = (t, given) else {
            return None;
        };
        let at = (self.type_params.iter()).position(|p| *p.name == **name)?;
        args.get(at)
    }
}

/// Where a bound is among the numbers of a type.
fn place(n: &BigInt, bytes: u32, signed: bool) -> Bound {
    let low = match signed {
        true => -(BigInt::from(1u8) << (8 * bytes - 1)),
        false => BigInt::zero(),
    };
    let distance = n - low;
    if distance.is_negative() {
        return Bound::Below;
    }
    match distance.to_u128() {
        Some(d) if d <= u128::MAX >> (128 - 8 * bytes) => Bound::At(d),
        _ => Bound::Above,
    }
}

/// What the conditions on a field say of it at a struct's arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    /// There are none, so its type says it.
    Nothing,
    /// A const parameter in one, or the type of the field, is not known.
    Open,
    /// These spare values, and no others.
    Spare(Option<Spare>),
}

/// The spare values that the conditions on the field `f` of `d`, of the type `t`
/// at the arguments `types`, leave it (`Kernel.conditionedField`).
pub fn read(d: &StructDecl, types: &[(Name, Ty)], f: &str, t: &Ty, pointer_bits: u32) -> Read {
    let mut conditions = (d.conditions.iter()).filter(|k| k.field == f).peekable();
    if conditions.peek().is_none() {
        return Read::Nothing;
    }
    let &Ty::Int {
        width,
        signed,
        size,
    } = t
    else {
        return match t {
            Ty::Param { .. } | Ty::Assoc { .. } => Read::Open,
            _ => Read::Nothing,
        };
    };
    let mut conditions = conditions
        .filter(|k| matches!(d.number_type(k), Some(own @ Ty::Int { .. }) if own == t || k.given.is_none()))
        .peekable();
    if conditions.peek().is_none() {
        return Read::Nothing;
    }
    let bits = if width == 0 || size {
        pointer_bits
    } else {
        width
    };
    let bytes = bits / 8;
    let known = |a: &str| match types.iter().find(|(b, _)| &**b == a) {
        Some((
            _,
            Ty::Const {
                arg: Len::Lit { n },
            },
        )) => Some(*n),
        _ => None,
    };
    let mut placed = vec![];
    for k in conditions {
        match k.bound.value(&known) {
            None => return Read::Open,
            Some(None) => {}
            Some(Some(n)) => placed.push((k.compare, place(&n, bytes, signed))),
        }
    }
    Read::Spare(conditioned(bytes, signed, &placed))
}
