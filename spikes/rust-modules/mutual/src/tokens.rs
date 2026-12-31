use crate::depth::{Place, deepest};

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
}
