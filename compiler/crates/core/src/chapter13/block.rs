//! A copy of a body. Each statement holds the rest of its block, so a copy
//! that called itself for the rest would need stack for every statement of a
//! long function. [`Stmt::clone`] calls itself only for a block in a block.

use super::Stmt;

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

        /// Where the rest of the statement's block is.
        fn rest(s: &mut Stmt) -> Option<&mut Stmt> {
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
    Select { p, v, proof } rest;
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
    Absurd { t };
}

impl Clone for Stmt {
    fn clone(&self) -> Stmt {
        let (mut copy, mut left) = first(self);
        let mut end = &mut copy;
        while let (Some(s), Some(at)) = (left, rest(end)) {
            (*at, left) = first(s);
            end = at;
        }
        copy
    }
}
