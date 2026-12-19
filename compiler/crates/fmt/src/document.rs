//! Groups store the width of their flat layout. Compute each width once,
//! bottom up, then choose layouts in a single forward pass.
use unicode_width::UnicodeWidthStr;

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Gap {
    Tight,
    Space,
    Soft,
    Wrap,
    Line,
    Blank,
}

use Gap::*;

enum Event<'a> {
    Start(usize),
    End(usize, usize),
    TrailingComma,
    Text(&'a str, usize),
    Gap(Gap, usize),
}

#[derive(Default)]
pub(crate) struct Document<'a> {
    events: Vec<Event<'a>>,
    groups: Vec<(usize, usize)>,
}

impl<'a> Document<'a> {
    pub fn start(&mut self) {
        self.groups.push((self.events.len(), 0));
        self.events.push(Event::Start(0));
    }

    fn add(&mut self, width: usize) {
        if let Some((_, total)) = self.groups.last_mut() {
            *total = total.saturating_add(width);
        }
    }

    pub fn end(&mut self, reserve: usize) {
        let (index, width) = self.groups.pop().unwrap();
        self.events[index] = Event::Start(width);
        self.events.push(Event::End(index, reserve));
        self.add(width);
    }

    pub fn text(&mut self, s: &'a str) {
        let width = s.width();
        self.add(if s.contains('\n') { usize::MAX } else { width });
        self.events.push(Event::Text(s, width));
    }

    // Zero width when flat. In a broken group it precedes any line comment.
    pub fn trailing_comma(&mut self) {
        self.events.push(Event::TrailingComma);
    }

    pub fn gap(&mut self, gap: Gap, indent: usize) {
        self.add(match gap {
            Line | Blank => usize::MAX,
            Space | Wrap => 1,
            Tight | Soft => 0,
        });
        if gap != Tight {
            self.events.push(Event::Gap(gap, indent));
        }
    }

    // A list that fits by itself may overflow once the return type or
    // final semicolon follows it. Count the unbreakable suffix up to the
    // next possible line break in one backwards pass. A header with an
    // explicit reservation counts just the opening brace or semicolon.
    fn reserve_suffixes(&mut self) {
        let mut suffix = 0usize;
        for i in (0..self.events.len()).rev() {
            match self.events[i] {
                Event::Start(_) => {}
                Event::End(start, reserve) => {
                    let Event::Start(width) = &mut self.events[start] else {
                        unreachable!()
                    };
                    *width = width.saturating_add(if reserve > 0 { reserve } else { suffix });
                }
                Event::Gap(Space, _) => suffix += 1,
                Event::Gap(_, _) => suffix = 0,
                Event::TrailingComma => suffix = 1,
                Event::Text(s, width) => {
                    if let Some((first, _)) = s.split_once('\n') {
                        suffix = first.width();
                    } else {
                        suffix += width;
                    }
                }
            }
        }
    }

    pub fn render(mut self, limit: usize) -> String {
        self.reserve_suffixes();
        let mut out = String::new();
        let mut column = 0usize;
        let mut broken = Vec::new();
        for event in self.events {
            match event {
                Event::Start(width) => broken.push(column.saturating_add(width) > limit),
                Event::TrailingComma => {
                    if broken.last() == Some(&true) {
                        out.push(',');
                        column += 1;
                    }
                }
                Event::End(..) => {
                    broken.pop();
                }
                Event::Text(s, width) => {
                    out.push_str(s);
                    column = s
                        .rsplit_once('\n')
                        .map_or(column + width, |(_, last)| last.width());
                }
                Event::Gap(gap, depth) => {
                    if matches!(gap, Line | Blank)
                        || (matches!(gap, Soft | Wrap) && broken.last() == Some(&true))
                    {
                        if gap == Blank {
                            out.push('\n');
                        }
                        out.push('\n');
                        column = depth * 4;
                        out.extend(std::iter::repeat_n(' ', column));
                    } else if matches!(gap, Space | Wrap) {
                        out.push(' ');
                        column += 1;
                    }
                }
            }
        }
        if !out.ends_with('\n') {
            out.push('\n');
        }
        out
    }
}
