use crate::depth::{Place, deepest};
#[cfg(test)]
use crate::{depth::{Reader, last_open}, stack::Shape};

macro_rules! tokens {
    ($($name:ident)*) => {
        /// Made by a macro: a parser of this file alone would not see it.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Token { $($name,)* }
    };
}
tokens! { Open Close Other End }

/// Takes a type that is declared in Proverb.
pub fn token_at(text: &[u8], place: Place) -> Token {
    match text.get(place.at) {
        Some(b'(') => Token::Open,
        Some(b')') => Token::Close,
        Some(_) => Token::Other,
        None => Token::End,
    }
}

/// Takes a closure, which Proverb writes.
pub fn each_token(text: &[u8], mut visit: impl FnMut(Token, usize)) {
    for at in 0..text.len() {
        visit(token_at(text, Place { at }), at);
    }
}

/// Calls a function that is written in Proverb.
pub fn describe(text: &str) -> String {
    match deepest(text.as_bytes()) {
        Some(found) => format!("{} deep, first at {}", found.level, found.place.at),
        None => "unbalanced".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_modules_call_each_other() {
        assert_eq!(describe("(a(b))(c)"), "2 deep, first at 2");
        assert_eq!(describe("plain"), "0 deep, first at 0");
        assert_eq!(describe("())"), "unbalanced");
        assert_eq!(describe("(()"), "unbalanced");
    }

    #[test]
    fn proverb_uses_generic_rust_and_enums_with_data() {
        let shape = |text: &str| Reader::new(10).shape(text.as_bytes());
        assert_eq!(shape("(a)(b)"), Shape::Closed);
        assert_eq!(shape("a))"), Shape::Extra(1));
        assert_eq!(shape("(a(b)(("), Shape::Open(6, 3));
        // it reads no further than its limit
        assert_eq!(Reader::new(3).shape(b"(a))"), Shape::Closed);
    }

    #[test]
    fn a_proverb_closure_changes_what_it_captures() {
        assert_eq!(last_open(b"(a(b))(c)", 9), (3, 6));
        // it looks only below its limit
        assert_eq!(last_open(b"(a(b))(c)", 6), (2, 2));
        assert_eq!(last_open(b"abc", 3), (0, 0));
    }
}
