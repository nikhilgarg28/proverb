//! Rust that borrows: what `words.prvb` uses.

/// The words of a text, each a part of it.
pub struct Parser<'a> {
    rest: &'a [u8],
}

impl<'a> Parser<'a> {
    pub fn new(text: &'a [u8]) -> Self {
        Parser { rest: text }
    }

    pub fn next(&mut self) -> Option<&'a [u8]> {
        let start = self.rest.iter().position(|b| *b != b' ')?;
        let rest = &self.rest[start..];
        let end = rest.iter().position(|b| *b == b' ').unwrap_or(rest.len());
        self.rest = &rest[end..];
        Some(&rest[..end])
    }
}

/// Names by number: `get` lends from the table itself.
pub struct Names {
    pub list: Vec<Vec<u8>>,
}

impl Names {
    pub fn get(&self, i: usize) -> Option<&[u8]> {
        self.list.get(i).map(Vec::as_slice)
    }
}
