/// A generic Rust type with methods, for Proverb to use.
pub struct Stack<T> {
    items: Vec<T>,
}

impl<T> Stack<T> {
    pub fn new() -> Self {
        Stack { items: Vec::new() }
    }

    pub fn push(&mut self, item: T) {
        self.items.push(item);
    }

    pub fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }
}

/// An enum whose variants hold data.
#[derive(Clone, PartialEq, Debug)]
pub enum Shape {
    Closed,
    /// The place of a `)` without a `(`.
    Extra(usize),
    /// The place of the last open `(`, and how many are open.
    Open(usize, usize),
}

pub fn larger<T>(a: T, b: T, first: bool) -> T {
    if first { a } else { b }
}
