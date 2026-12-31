//! References in both directions across the boundary: `words` is Proverb.

pub mod parser;
pub mod words;

#[cfg(test)]
mod tests {
    use crate::parser::Names;
    use crate::words::{Cursor, count, either, longest};

    #[test]
    fn a_result_borrows_from_the_argument() {
        let text = b"a language with proofs".to_vec();
        let word = longest(&text).unwrap();
        assert_eq!(word, b"language");
        assert_eq!(word.as_ptr(), text[2..].as_ptr());
        assert_eq!(longest(b"  "), None);
        assert_eq!(count(&text), 4);
    }

    #[test]
    fn a_proverb_type_borrows() {
        let text = b"abcdef".to_vec();
        let mut cursor = Cursor::new(&text);
        let first = cursor.take(2);
        // the parts don't borrow the cursor
        let second = cursor.take(3);
        assert_eq!((first, second), (Some(&b"ab"[..]), Some(&b"cde"[..])));
        assert_eq!(cursor.take(2), None);
        assert_eq!(cursor.take(1), Some(&b"f"[..]));
    }

    #[test]
    fn a_method_that_lends_from_self() {
        let names = Names { list: vec![b"x".to_vec(), b"y".to_vec()] };
        assert_eq!(either(&names, 7, 1), Some(&b"y"[..]));
        assert_eq!(either(&names, 0, 1), Some(&b"x"[..]));
        assert_eq!(either(&names, 8, 9), None);
    }
}
