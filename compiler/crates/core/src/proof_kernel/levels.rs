//! Portable expressions in declarations and requests. Interning normalizes
//! an expression in the destination store. No id crosses a store boundary.
use super::{List, Result, Store};
use proverb_store::terms::levels::OPEN;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

#[derive(Debug, Clone, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Level {
    Num(u32),
    Param { index: u32 },
    Succ { u: Box<Level> },
    Max { a: Box<Level>, b: Box<Level> },
}

// Lean's derived representation tags numeric leaves inside an expression.
// A top-level numeral keeps the original compact JSON representation.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
enum Form {
    Num { n: u32 },
    Param { index: u32 },
    Succ { u: Box<Form> },
    Max { a: Box<Form>, b: Box<Form> },
}
impl From<&Level> for Form {
    fn from(l: &Level) -> Self {
        match l {
            Level::Num(n) => Self::Num { n: *n },
            Level::Param { index } => Self::Param { index: *index },
            Level::Succ { u } => Self::Succ {
                u: Box::new(Self::from(&**u)),
            },
            Level::Max { a, b } => Self::Max {
                a: Box::new(Self::from(&**a)),
                b: Box::new(Self::from(&**b)),
            },
        }
    }
}
impl From<Form> for Level {
    fn from(f: Form) -> Self {
        match f {
            Form::Num { n } => Self::Num(n),
            Form::Param { index } => Self::Param { index },
            Form::Succ { u } => Self::Succ {
                u: Box::new((*u).into()),
            },
            Form::Max { a, b } => Self::Max {
                a: Box::new((*a).into()),
                b: Box::new((*b).into()),
            },
        }
    }
}
impl Serialize for Level {
    fn serialize<S: Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        if s.is_human_readable()
            && let Self::Num(n) = self
        {
            return s.serialize_u32(*n);
        }
        Form::from(self).serialize(s)
    }
}
impl<'de> Deserialize<'de> for Level {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Json {
            Number(u32),
            Expression(Form),
        }
        if !d.is_human_readable() {
            return Form::deserialize(d).map(Into::into);
        }
        Ok(match Json::deserialize(d)? {
            Json::Number(n) => Self::Num(n),
            Json::Expression(f) => f.into(),
        })
    }
}
impl From<u32> for Level {
    fn from(n: u32) -> Self {
        Self::Num(n)
    }
}
impl Level {
    pub fn param(index: u32) -> Self {
        Self::Param { index }
    }
    pub fn intern(&self, s: &mut Store) -> Result<u32> {
        match self {
            Self::Num(n) if *n < OPEN => Ok(*n),
            Self::Num(_) => Err("universe level overflow".into()),
            Self::Param { index } => s.level_param(*index),
            Self::Succ { u } => {
                let u = u.intern(s)?;
                s.level_succ(u)
            }
            Self::Max { a, b } => {
                let a = a.intern(s)?;
                let b = b.intern(s)?;
                s.level_max(a, b)
            }
        }
    }
    pub fn read(s: &Store, u: u32) -> Self {
        if u < OPEN {
            return Self::Num(u);
        }
        let words = s.level_parts(u).expect("validated level");
        let mut out = (words[0] != 0).then(|| Self::Num(words[0]));
        for p in words[1..].as_chunks::<2>().0 {
            let mut l = Self::param(p[0]);
            for _ in 0..p[1] {
                l = Self::Succ { u: Box::new(l) };
            }
            out = Some(match out {
                Some(a) => Self::Max {
                    a: Box::new(a),
                    b: Box::new(l),
                },
                None => l,
            });
        }
        out.unwrap()
    }
    pub fn intern_list(s: &mut Store, ls: &[Self]) -> Result<Vec<u32>> {
        ls.iter().map(|l| l.intern(s)).collect()
    }
    pub fn read_list(s: &Store, ls: List) -> Vec<Self> {
        s.items(ls).iter().map(|&l| Self::read(s, l)).collect()
    }
}
impl std::fmt::Display for Level {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Num(n) => write!(f, "{n}"),
            Self::Param { index } => write!(f, "u{index}"),
            Self::Succ { u } => write!(f, "succ({u})"),
            Self::Max { a, b } => write!(f, "max({a}, {b})"),
        }
    }
}

impl Level {
    /// The store performs full normalization. Keep the portable form
    /// compact for the common cases while building declarations.
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Num(a), Self::Num(b)) => Self::Num(a.max(b)),
            (a, b) if a == b => a,
            (Self::Num(0), b) | (b, Self::Num(0)) => b,
            // Parameters are positive. Match the store's normal form so
            // declarations survive a binary round trip unchanged.
            (Self::Num(1), p @ Self::Param { .. }) | (p @ Self::Param { .. }, Self::Num(1)) => p,
            (p @ Self::Param { .. }, n @ Self::Num(_)) => n.join(p),
            (a, b) => Self::Max {
                a: Box::new(a),
                b: Box::new(b),
            },
        }
    }
}
