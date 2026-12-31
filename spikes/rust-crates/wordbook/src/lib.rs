//! A small ordinary Rust library, written without Proverb in mind: owned
//! types, borrows, an error type, an enum with data, an iterator, a callback,
//! a trait that others implement, and a panic.
use std::collections::BTreeMap;
use std::fmt;

/// How often each word was seen.
#[derive(Clone, Debug, Default)]
pub struct Book {
    counts: BTreeMap<String, u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

#[derive(Debug)]
pub enum LoadError {
    Empty,
    BadCount { line: usize },
    TooLong(u64),
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadError::Empty => write!(f, "nothing to load"),
            LoadError::BadCount { line } => write!(f, "line {line}: not a count"),
            LoadError::TooLong(n) => write!(f, "{n} bytes is too long"),
        }
    }
}

impl std::error::Error for LoadError {}

/// Chooses which words count.
pub trait Filter {
    fn keep(&self, word: &str) -> bool;
}

impl Book {
    pub fn new() -> Self {
        Self::default()
    }

    /// Reads lines such as `apple 3`.
    pub fn load(text: &str) -> Result<Book, LoadError> {
        if text.is_empty() {
            return Err(LoadError::Empty);
        }
        if text.len() > 1000 {
            return Err(LoadError::TooLong(text.len() as u64));
        }
        let mut book = Book::new();
        for (i, line) in text.lines().enumerate() {
            let bad = LoadError::BadCount { line: i + 1 };
            let Some((word, count)) = line.split_once(' ') else { return Err(bad) };
            let Ok(count) = count.parse() else { return Err(bad) };
            book.counts.insert(word.to_string(), count);
        }
        Ok(book)
    }

    pub fn add(&mut self, word: &str) -> u32 {
        let n = self.counts.entry(word.to_string()).or_insert(0);
        *n += 1;
        *n
    }

    pub fn add_all(&mut self, text: &str, filter: &dyn Filter) {
        text.split_whitespace().filter(|w| filter.keep(w)).for_each(|w| {
            self.add(w);
        });
    }

    pub fn len(&self) -> usize {
        self.counts.len()
    }

    pub fn count(&self, word: &str) -> Option<u32> {
        self.counts.get(word).copied()
    }

    /// Panics if the word was never seen.
    pub fn must_count(&self, word: &str) -> u32 {
        self.counts[word]
    }

    /// A borrow from the book.
    pub fn longest(&self) -> Option<&str> {
        self.counts.keys().map(|w| w.as_str()).max_by_key(|w| w.len())
    }

    pub fn iter(&self) -> Iter<'_> {
        Iter { rest: self.counts.iter() }
    }

    /// Calls `f` with each word and its count.
    pub fn each(&self, mut f: impl FnMut(&str, u32)) {
        for (word, n) in &self.counts {
            f(word, *n);
        }
    }

    pub fn merge(&mut self, other: Book) {
        for (word, n) in other.counts {
            *self.counts.entry(word).or_insert(0) += n;
        }
    }
}

/// The words and their counts, in order.
pub struct Iter<'a> {
    rest: std::collections::btree_map::Iter<'a, String, u32>,
}

impl<'a> Iterator for Iter<'a> {
    type Item = (&'a str, u32);
    fn next(&mut self) -> Option<Self::Item> {
        self.rest.next().map(|(w, n)| (w.as_str(), *n))
    }
}

/// Where the first of two spans that overlap begins.
pub fn overlap(a: Span, b: &Span) -> Option<Span> {
    let span = Span { start: a.start.max(b.start), end: a.end.min(b.end) };
    (span.start < span.end).then_some(span)
}

pub fn shout(text: &str) -> String {
    text.to_uppercase()
}

/// What a program is not given, since the text would have to live on.
impl Book {
    pub fn note(&mut self, word: impl Into<std::borrow::Cow<'static, str>>) {
        self.add(&word.into());
    }
    pub fn mark(&mut self, word: &'static str) {
        self.add(word);
    }
}

/// `x` may be kept, though the signature shows it only in a bound.
pub fn fill<'a, V: Extend<&'a u32>>(v: &mut V, x: &'a u32) {
    v.extend([x]);
}

/// Rust keeps it on one thread.
pub struct Local {
    n: std::rc::Rc<u32>,
}

impl Local {
    pub fn new() -> Self {
        Local { n: std::rc::Rc::new(1) }
    }
    pub fn get(&self) -> u32 {
        *self.n
    }
}

/// A book that can be changed in place.
pub struct Shelf {
    first: Book,
}

impl Shelf {
    pub fn new() -> Self {
        Shelf { first: Book::new() }
    }
    pub fn first_mut(&mut self) -> &mut Book {
        &mut self.first
    }
    pub fn first(&self) -> &Book {
        &self.first
    }
}
