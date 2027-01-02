//! What `document.prvb` asks of `str`, where Rust's own form is generic over
//! patterns (`split_once`, `ends_with`) or is a trait of another crate's.
use unicode_width::UnicodeWidthStr;

pub fn width(s: &str) -> usize {
    s.width()
}

/// The width up to the first line break, if there is one.
pub fn first_line(s: &str) -> Option<usize> {
    s.split_once('\n').map(|(first, _)| first.width())
}

/// The width after the last line break, if there is one.
pub fn last_line(s: &str) -> Option<usize> {
    s.rsplit_once('\n').map(|(_, last)| last.width())
}

pub fn ends_line(s: &String) -> bool {
    s.ends_with('\n')
}
