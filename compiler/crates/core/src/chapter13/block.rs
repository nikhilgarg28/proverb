//! The copy and the stored form of a body. Each statement holds the rest of
//! its block, so code that called itself for the rest would need stack for
//! every statement of a long function. What is here loops along a block, and
//! calls itself only for a block in a block.

use super::{Stmt, terms};
use serde::de::{Error, SeqAccess, Visitor};
use serde::ser::SerializeSeq;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Defines `first` and `rest` by the fields of each statement. Those before
/// the `-` hold the rest of their block, in the field after the braces.
macro_rules! statements {
    ($($head:ident { $($field:ident),* } $rest:ident;)* - $($last:ident { $($of:ident),* };)*) => {
        /// The statement by itself, before an empty rest, and the rest.
        fn first(s: &Stmt) -> (Stmt, Option<&Stmt>) {
            match s {
                $(Stmt::$head { $($field,)* $rest } => {
                    let s = Stmt::$head { $($field: $field.clone(),)* $rest: Box::new(EMPTY) };
                    (s, Some($rest))
                })*
                $(Stmt::$last { $($of),* } => (Stmt::$last { $($of: $of.clone()),* }, None),)*
            }
        }

        /// The rest of the statement's block.
        fn after(s: &Stmt) -> Option<&Stmt> {
            match s {
                $(Stmt::$head { $rest, .. } => Some($rest),)*
                $(Stmt::$last { .. } => None,)*
            }
        }

        /// Where the rest of the statement's block is.
        fn rest(s: &mut Stmt) -> Option<&mut Box<Stmt>> {
            match s {
                $(Stmt::$head { $rest, .. } => Some($rest),)*
                $(Stmt::$last { .. } => None,)*
            }
        }
    };
}

/// What stands for a rest that is not copied yet.
const EMPTY: Stmt = Stmt::Jump {
    j: String::new(),
    args: vec![],
};

statements! {
    Var { x, ty } rest;
    Assign { p, r } rest;
    LetE { x, ty, value } rest;
    Unpack { p } rest;
    Destruct { p } rest;
    Pack { p, proofs } rest;
    Select { p, v, proof, h } rest;
    Address { q, h, p } rest;
    Asm { arch, inputs, new } rest;
    EndAsm { gone } rest;
    Labels { points } rest;
    Branch { r, h, taken } rest;
    SelectVal { o, v, proof, h, binds } rest;
    Join { j, listed, params, body } rest;
    Loop { l, listed, params, inits, exit_listed, exit_params, body } rest;
    EndE { x } rest;
    Clear { p } rest;
    Bind { x, p } rest;
    Hold { x, exclusive, p, apart } rest;
    HoldCall { x, f, args, largs, binds, apart } rest;
    Release { x, binds } rest;
    Enter { v, f, x, args, binds } rest;
    OpenAny { p, ty, types, logicals } body;
    -
    Case { o, h, arms };
    CasePlace { exclusive, p, h, arms };
    Jump { j, args };
    Continue { l, args };
    Break { l, args };
    Ret { o, gives };
    RetPlaces { ps, gives };
    Goto { r, taken };
    Absurd { t };
}

impl Clone for Stmt {
    fn clone(&self) -> Stmt {
        let (mut copy, mut left) = first(self);
        let mut end = &mut copy;
        while let (Some(s), Some(at)) = (left, rest(end)) {
            (**at, left) = first(s);
            end = at;
        }
        copy
    }
}

impl Drop for Stmt {
    fn drop(&mut self) {
        // The rest of a statement whose rest is itself long is taken out
        // first, so that no statement drops a block.
        let take = |s: &mut Stmt| {
            let rest = rest(s)?;
            after(rest)?;
            // The box alone moves. A statement is large.
            Some(std::mem::replace(rest, Box::new(EMPTY)))
        };
        let mut left = take(self);
        while let Some(mut s) = left {
            left = take(&mut s);
        }
    }
}

/// In the stored form ([`terms::with_ids`]) a block is the list of its
/// statements, each without its rest. In the others a statement holds its
/// rest, as in memory.
impl Serialize for Stmt {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if !terms::as_ids() {
            return Stmt::serialize(self, s);
        }
        let block = || std::iter::successors(Some(self), |s| after(s));
        let mut out = s.serialize_seq(Some(block().count()))?;
        for s in block() {
            out.serialize_element(&Alone(s))?;
        }
        out.end()
    }
}

impl<'de> Deserialize<'de> for Stmt {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if !terms::as_ids() {
            return Stmt::deserialize(d);
        }
        d.deserialize_seq(Block)
    }
}

/// A statement without its rest.
struct Alone<S>(S);

impl Serialize for Alone<&Stmt> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        Stmt::serialize(self.0, s)
    }
}

impl<'de> Deserialize<'de> for Alone<Box<Stmt>> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Stmt::deserialize(d).map(|s| Alone(Box::new(s)))
    }
}

struct Block;

impl<'de> Visitor<'de> for Block {
    type Value = Stmt;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the statements of a block")
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut statements: A) -> Result<Stmt, A::Error> {
        let ends = || A::Error::custom("a block ends with the statement that has no rest");
        let Alone(mut block) = statements.next_element()?.ok_or_else(ends)?;
        let mut end = &mut block;
        while let Some(Alone(s)) = statements.next_element()? {
            let at = rest(end).ok_or_else(ends)?;
            *at = s;
            end = at;
        }
        match rest(end) {
            None => Ok(*block),
            Some(_) => Err(ends()),
        }
    }
}

/// The field of a statement that holds the rest of its block.
pub(super) mod rest_of_block {
    use super::*;

    pub fn serialize<S: Serializer>(rest: &Stmt, s: S) -> Result<S::Ok, S::Error> {
        if terms::as_ids() {
            return s.serialize_unit();
        }
        Serialize::serialize(rest, s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Box<Stmt>, D::Error> {
        if terms::as_ids() {
            return <()>::deserialize(d).map(|()| Box::new(EMPTY));
        }
        Deserialize::deserialize(d)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::{Place, new_store};

    fn clear(rest: Stmt) -> Stmt {
        let p = Place::Loc { x: "a".into() };
        let rest = Box::new(rest);
        Stmt::Clear { p, rest }
    }

    /// `n` statements, a loop whose body has as many, and a jump.
    fn body(n: usize) -> Stmt {
        let block = |end: Stmt| (0..n).fold(end, |rest, _| clear(rest));
        block(Stmt::Loop {
            l: "l".into(),
            listed: vec![],
            params: vec![],
            inits: vec![],
            exit_listed: vec![],
            exit_params: vec![],
            body: Box::new(block(EMPTY)),
            rest: Box::new(block(EMPTY)),
        })
    }

    fn length(s: &Stmt) -> usize {
        std::iter::successors(Some(s), |s| after(s)).count()
    }

    #[test]
    fn a_block_is_copied_stored_and_dropped_without_stack_for_each_statement() {
        let stored = |body: &Stmt| -> (Vec<u8>, Stmt) {
            terms::with_ids(&mut new_store(), || {
                let bytes = postcard::to_allocvec(body).unwrap();
                let read = postcard::from_bytes(&bytes).unwrap();
                (bytes, read)
            })
        };
        let long = body(100_000);
        assert_eq!(length(&long.clone()), 200_002);
        assert_eq!(length(&stored(&long).1), 200_002);

        let short = body(3);
        assert_eq!(short.clone(), short);
        let (mut bytes, read) = stored(&short);
        assert_eq!(read, short);
        // a block that stops at a statement with a rest is no block
        assert_eq!(bytes[0], 8);
        bytes[0] = 7;
        let cut = terms::with_ids(&mut new_store(), || postcard::from_bytes::<Stmt>(&bytes));
        assert!(cut.is_err());

        // elsewhere a statement holds its rest
        let json = terms::with_store(&mut new_store(), || serde_json::to_value(&short).unwrap());
        assert!(json["clear"]["rest"]["clear"]["rest"].is_object());
    }
}
