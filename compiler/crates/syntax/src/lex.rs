//! Source text to tokens.
//!
//! White space and comments are not tokens. A comment runs from `//` to the
//! end of its line; where each one is is kept, since tools read some of
//! them. Lexing never fails: text that is not Proverb becomes an `Unknown`
//! token and a diagnostic.

use crate::codes;
use crate::diag::{Diagnostic, Span};
use crate::kind::Kind;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Tok {
    pub kind: Kind,
    pub start: u32,
    pub end: u32,
}

impl Tok {
    pub fn span(self) -> Span {
        Span::new(self.start, self.end)
    }
}

pub struct Lexed {
    /// the tokens in order, ending with one `Eof`
    pub toks: Vec<Tok>,
    pub comments: Vec<Span>,
    pub diags: Vec<Diagnostic>,
}

const INT_SUFFIXES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];
const FLOAT_SUFFIXES: &[&str] = &["f32", "f64"];

fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_ascii_alphabetic() || (!c.is_ascii() && c.is_alphabetic())
}

fn is_ident_part(c: char) -> bool {
    c == '_' || c.is_ascii_alphanumeric() || (!c.is_ascii() && c.is_alphanumeric())
}

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    out: Lexed,
    /// whether a Rust lifetime has been reported; one report says it for all
    lifetime_reported: bool,
}

/// Return the UTF-8 text of an ordinary or raw string token.
pub fn string_value(token: &str) -> Option<String> {
    if let Some(raw) = token.strip_prefix("r\"") {
        return Some(raw.strip_suffix('"')?.into());
    }
    let body = token.strip_prefix('"')?.strip_suffix('"')?;
    if !body.contains('\\') {
        return Some(body.into());
    }
    let mut text = String::with_capacity(body.len());
    let mut rest = body;
    while !rest.is_empty() {
        if let Some(escape) = rest.strip_prefix('\\') {
            let (consumed, value) = decode_escape(escape, false);
            text.push(value.ok()?);
            rest = &escape[consumed..];
        } else {
            let c = rest.chars().next()?;
            text.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    Some(text)
}

/// Decode the character after the opening backslash and report how much
/// input to consume even on an error, so the lexer can highlight the escape.
fn decode_escape(rest: &str, byte: bool) -> (usize, Result<char, &'static str>) {
    let Some(c) = rest.chars().next() else {
        return (0, Err("an escape needs a character after the backslash"));
    };
    let consumed = c.len_utf8();
    let tail = &rest[consumed..];
    let value = match c {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        '\\' | '\'' | '"' => c,
        '0' => '\0',
        'x' => {
            let Some(hex) = tail
                .get(..2)
                .filter(|s| s.bytes().all(|b| b.is_ascii_hexdigit()))
            else {
                // Keep malformed digits in the literal, but leave its delimiter
                // and any subsequent escape for the lexer.
                let malformed: usize = tail
                    .chars()
                    .take(2)
                    .take_while(|c| !matches!(c, '\'' | '"' | '\\' | '\r' | '\n'))
                    .map(char::len_utf8)
                    .sum();
                return (
                    consumed + malformed,
                    Err("`\\x` is followed by two hexadecimal digits"),
                );
            };
            let value = u8::from_str_radix(hex, 16).expect("two hexadecimal digits");
            return (
                consumed + 2,
                if byte || value <= 0x7f {
                    Ok(char::from(value))
                } else {
                    Err("in a string `\\x` goes up to `\\x7F`; a larger value is not a character")
                },
            );
        }
        'u' => {
            let Some(braces) = tail.strip_prefix('{') else {
                return (
                    consumed,
                    Err("`\\u` is followed by the character's number in braces, as in `\\u{e9}`"),
                );
            };
            let Some((digits, _)) = braces.split_once('}') else {
                return (
                    consumed,
                    Err("`\\u` is followed by the character's number in braces, as in `\\u{e9}`"),
                );
            };
            let len = consumed + digits.len() + 2;
            if byte {
                return (len, Err("use `\\xNN` for a byte escape"));
            }
            let digits = digits.strip_prefix('_').map_or(digits, |_| "");
            let mut clean = digits.bytes().filter(|b| *b != b'_').peekable();
            let scalar = if clean.peek().is_none() {
                None
            } else {
                clean
                    .try_fold(0u32, |value, digit| {
                        let hex = char::from(digit).to_digit(16)?;
                        value.checked_mul(16)?.checked_add(hex)
                    })
                    .and_then(char::from_u32)
            };
            return (len, scalar.ok_or("this is not the number of a character"));
        }
        _ => {
            return (
                consumed,
                Err(
                    "the escapes are `\\n`, `\\r`, `\\t`, `\\\\`, `\\\"`, `\\'`, `\\0`, `\\xNN` and `\\u{..}`",
                ),
            );
        }
    };
    (consumed, Ok(value))
}

/// Return the scalar or byte represented by a character token.
pub fn character_value(token: &str) -> Option<u32> {
    let (byte, token) = token
        .strip_prefix('b')
        .map_or((false, token), |token| (true, token));
    let body = token.strip_prefix('\'')?.strip_suffix('\'')?;
    let value = if let Some(escape) = body.strip_prefix('\\') {
        let (length, value) = decode_escape(escape, byte);
        (length == escape.len()).then_some(value.ok()?)?
    } else {
        let mut chars = body.chars();
        let c = chars.next()?;
        (chars.next().is_none() && (!byte || c.is_ascii())).then_some(c)?
    };
    Some(u32::from(value))
}

pub fn lex(text: &str) -> Lexed {
    let mut lx = Lexer {
        text,
        bytes: text.as_bytes(),
        pos: 0,
        lifetime_reported: false,
        out: Lexed {
            toks: Vec::with_capacity(text.len() / 4 + 1),
            comments: Vec::new(),
            diags: Vec::new(),
        },
    };
    lx.run();
    lx.out
}

impl Lexer<'_> {
    fn peek(&self, ahead: usize) -> u8 {
        self.bytes.get(self.pos + ahead).copied().unwrap_or(0)
    }

    fn char_here(&self) -> Option<char> {
        self.text[self.pos..].chars().next()
    }

    fn push(&mut self, kind: Kind, start: usize) {
        self.out.toks.push(Tok {
            kind,
            start: start as u32,
            end: self.pos as u32,
        });
    }

    fn error(&mut self, d: Diagnostic) {
        self.out.diags.push(d);
    }

    fn run(&mut self) {
        while self.pos < self.bytes.len() {
            let start = self.pos;
            let b = self.bytes[start];
            match b {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                b'/' if self.peek(1) == b'/' => {
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                    self.out
                        .comments
                        .push(Span::new(start as u32, self.pos as u32));
                }
                b'"' => self.string(start, 1, true),
                b'r' if self.raw_hashes().is_some() => self.raw_string(start),
                b'f' if self.peek(1) == b'"' => self.string(start, 2, true),
                b'b' if self.peek(1) == b'"' => self.string(start, 2, true),
                b'b' if self.peek(1) == b'\'' => {
                    self.pos += 1;
                    self.character(start);
                }
                b'\'' => self.character(start),
                b'0'..=b'9' => self.number(start),
                b'`' => self.template(start),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.word(start),
                _ if b.is_ascii() => self.punctuation(start),
                _ => match self.char_here() {
                    Some(c) if is_ident_start(c) => self.word(start),
                    _ => self.punctuation(start),
                },
            }
        }
        let end = self.bytes.len();
        self.pos = end;
        self.push(Kind::Eof, end);
    }

    fn raw_hashes(&self) -> Option<usize> {
        let mut hashes = 0;
        while self.peek(hashes + 1) == b'#' {
            hashes += 1;
        }
        (self.peek(hashes + 1) == b'"').then_some(hashes)
    }

    fn raw_string(&mut self, start: usize) {
        let hashes = self.raw_hashes().expect("raw string prefix");
        self.pos += hashes + 2;
        while self.pos < self.bytes.len() {
            if self.peek(0) == b'"' && (1..=hashes).all(|n| self.peek(n) == b'#') {
                self.pos += hashes + 1;
                self.push(Kind::Str, start);
                return;
            }
            self.pos += 1;
        }
        self.error(Diagnostic::new(
            codes::UNCLOSED_LITERAL,
            "unclosed raw string",
            Span::new(start as u32, self.pos as u32),
            "expected matching quotes and hashes",
        ));
        self.push(Kind::Str, start);
    }

    fn word(&mut self, start: usize) {
        loop {
            // ASCII a byte at a time; anything else a character at a time
            match self.bytes.get(self.pos) {
                Some(b) if b.is_ascii_alphanumeric() || *b == b'_' => self.pos += 1,
                Some(b) if b.is_ascii() => break,
                Some(_) => match self.char_here() {
                    Some(c) if is_ident_part(c) => self.pos += c.len_utf8(),
                    _ => break,
                },
                None => break,
            }
        }
        let word = &self.text[start..self.pos];
        // every keyword is two to nine letters long and starts with a letter
        // from `a` to `w`, or is `Self`
        let first = word.as_bytes()[0];
        let kind = if word == "_" {
            Kind::Underscore
        } else if (2..=9).contains(&word.len()) && (first.is_ascii_lowercase() || first == b'S') {
            Kind::keyword(word).unwrap_or(Kind::Ident)
        } else {
            Kind::Ident
        };
        self.push(kind, start);
    }

    fn digits(&mut self, ok: impl Fn(u8) -> bool) -> usize {
        let mut n = 0;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if ok(b) {
                n += 1;
            } else if b != b'_' {
                break;
            }
            self.pos += 1;
        }
        n
    }

    fn number(&mut self, start: usize) {
        let mut float = false;
        let radix = match (self.bytes[start], self.peek(1)) {
            (b'0', b'x') => Some(("hexadecimal", 16)),
            (b'0', b'o') => Some(("octal", 8)),
            (b'0', b'b') => Some(("binary", 2)),
            _ => None,
        };
        if let Some((name, radix)) = radix {
            self.pos += 2;
            let n = self.digits(|b| (b as char).is_digit(radix));
            if n == 0 {
                let span = Span::new(start as u32, self.pos as u32);
                self.error(Diagnostic::new(
                    codes::BAD_NUMBER,
                    format!("a {name} number needs at least one digit"),
                    span,
                    "no digits follow this",
                ));
            }
        } else {
            self.digits(|b| b.is_ascii_digit());
            // `1.5` is one number; `1..5` is a range and `1.max(2)` a call
            if self.peek(0) == b'.' && self.peek(1).is_ascii_digit() {
                float = true;
                self.pos += 1;
                self.digits(|b| b.is_ascii_digit());
            }
            let sign = usize::from(matches!(self.peek(1), b'+' | b'-'));
            if matches!(self.peek(0), b'e' | b'E') && self.peek(1 + sign).is_ascii_digit() {
                float = true;
                self.pos += 1 + sign;
                self.digits(|b| b.is_ascii_digit());
            }
        }
        // a suffix names the type: `7u32`, `0.5f64`
        let suffix_start = self.pos;
        while let Some(c) = self.char_here() {
            if !is_ident_part(c) {
                break;
            }
            self.pos += c.len_utf8();
        }
        let suffix = &self.text[suffix_start..self.pos];
        if !suffix.is_empty() {
            let is_float_type = FLOAT_SUFFIXES.contains(&suffix);
            let known = is_float_type || (INT_SUFFIXES.contains(&suffix) && !float);
            if is_float_type && radix.is_none() {
                float = true;
            }
            if !known || (is_float_type && radix.is_some()) {
                let span = Span::new(suffix_start as u32, self.pos as u32);
                let number = &self.text[start..suffix_start];
                let d = if INT_SUFFIXES.contains(&suffix) {
                    Diagnostic::new(
                        codes::BAD_NUMBER,
                        format!("`{number}` has a fraction or exponent, and `{suffix}` is an integer type"),
                        span,
                        "an integer type",
                    )
                    .help("the types a number with a fraction can have are `f32` and `f64`")
                } else if is_float_type {
                    Diagnostic::new(
                        codes::BAD_NUMBER,
                        format!(
                            "`{number}` is written in another base, and `{suffix}` is not an integer type"
                        ),
                        span,
                        "not an integer type",
                    )
                } else {
                    Diagnostic::new(
                        codes::BAD_NUMBER,
                        format!("`{suffix}` after the number `{number}` is not a type a number can have"),
                        span,
                        "not a number's type",
                    )
                    .help("the types are `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `i8`, `i16`, `i32`, `i64`, `i128`, `isize`, `f32` and `f64`")
                };
                self.error(d);
            }
        }
        self.push(if float { Kind::Float } else { Kind::Int }, start);
    }

    /// An escape, with `self.pos` at its backslash. Leaves `self.pos` after it.
    fn escape(&mut self, bytes_allowed: bool) {
        let start = self.pos;
        let (consumed, value) = decode_escape(&self.text[start + 1..], bytes_allowed);
        self.pos += 1 + consumed;
        let problem = if consumed == 0 { None } else { value.err() };
        if let Some(why) = problem {
            let span = Span::new(start as u32, self.pos as u32);
            let written = &self.text[start..self.pos];
            self.error(
                Diagnostic::new(
                    codes::BAD_ESCAPE,
                    format!("`{written}` is not an escape"),
                    span,
                    "not an escape",
                )
                .note(why),
            );
        }
    }

    /// A string whose opening quote ends `prefix` bytes after `start`.
    fn string(&mut self, start: usize, prefix: usize, escapes: bool) {
        let raw = self.bytes[start] == b'r';
        let bytes = self.bytes[start] == b'b';
        self.pos = start + prefix;
        loop {
            match self.peek(0) {
                b'"' => {
                    self.pos += 1;
                    break;
                }
                // a string ends on the line it starts on
                0 | b'\n' if self.pos >= self.bytes.len() || self.bytes[self.pos] == b'\n' => {
                    let quote = Span::new(start as u32, (start + prefix) as u32);
                    self.error(
                        Diagnostic::new(
                            codes::UNCLOSED_LITERAL,
                            "this string is never closed",
                            quote,
                            "the string starts here",
                        )
                        .also(Span::at(self.pos as u32), "and has no closing `\"` by the end of the line")
                        .note("a string ends on the line it starts on; write `\\n` for a line break inside one"),
                    );
                    break;
                }
                b'\\' if !raw && escapes => self.escape(bytes),
                b'\\' if !raw => self.pos += 2.min(self.bytes.len() - self.pos),
                _ => self.pos += self.char_here().map_or(1, char::len_utf8),
            }
        }
        self.push(Kind::Str, start);
    }

    /// A character, with `self.pos` at its opening quote.
    fn character(&mut self, start: usize) {
        let quote = self.pos;
        let bytes = quote > start;
        self.pos += 1;
        // `'a` with no closing quote is how Rust writes a lifetime
        let name_len: usize = self.text[self.pos..]
            .chars()
            .take_while(|c| is_ident_part(*c))
            .map(char::len_utf8)
            .sum();
        if name_len > 0 && self.bytes.get(self.pos + name_len) != Some(&b'\'') {
            self.pos += name_len;
            let span = Span::new(start as u32, self.pos as u32);
            let name = &self.text[quote + 1..self.pos];
            if !self.lifetime_reported {
                self.lifetime_reported = true;
                self.error(
                    Diagnostic::new(
                        codes::QUOTED_LIFETIME,
                        format!("`'{name}` is not how a lifetime is written"),
                        span,
                        "a quote starts a character, as in `'x'`",
                    )
                    .note("a lifetime is a logical parameter like any other, with the type `Lifetime`")
                    .help(format!(
                        "declare it among the generic parameters as `{name}: Lifetime` and use it as `{name}`, as in `Ref<{name}, T>`"
                    )),
                );
            }
            self.push(Kind::Unknown, start);
            return;
        }
        let prior_errors = self.out.diags.len();
        match self.peek(0) {
            b'\\' => self.escape(bytes),
            b'\'' | b'\n' | 0 => {}
            _ => self.pos += self.char_here().map_or(1, char::len_utf8),
        }
        if self.peek(0) == b'\'' {
            self.pos += 1;
            let text = &self.text[start..self.pos];
            if self.out.diags.len() == prior_errors && character_value(text).is_none() {
                let span = Span::new(start as u32, self.pos as u32);
                self.error(Diagnostic::new(
                    codes::BAD_CHARACTER,
                    if bytes {
                        "a byte literal must contain one ASCII character or byte escape"
                    } else {
                        "a character literal must contain one Unicode scalar value"
                    },
                    span,
                    "invalid character literal",
                ));
            }
        } else {
            let span = Span::new(quote as u32, quote as u32 + 1);
            self.error(
                Diagnostic::new(
                    codes::UNCLOSED_LITERAL,
                    "this character is never closed",
                    span,
                    "a quote starts a character, as in `'x'`",
                )
                .also(Span::at(self.pos as u32), "a closing `'` belongs here"),
            );
        }
        self.push(Kind::Char, start);
    }

    /// A template: from a backtick to the backtick that closes it. Inside
    /// `$( .. )` the text is ordinary code again, where strings, characters,
    /// comments and templates of its own may stand; their backticks and
    /// parentheses do not count.
    fn template(&mut self, start: usize) {
        match template_end(self.bytes, start) {
            Ok(end) => self.pos = end,
            Err(end) => {
                self.pos = end;
                self.error(
                    Diagnostic::new(
                        codes::UNCLOSED_LITERAL,
                        "this template is never closed",
                        Span::new(start as u32, start as u32 + 1),
                        "the template starts here",
                    )
                    .also(
                        Span::at(end as u32),
                        "and has no closing backtick by the end of the file",
                    ),
                );
            }
        }
        self.push(Kind::Template, start);
    }

    fn punctuation(&mut self, start: usize) {
        use Kind::*;
        let rest = &self.bytes[start..];
        const TABLE: &[(&[u8], Kind)] = &[
            (b"===", EqEqEq),
            (b"==>", Implies),
            (b"!==", NeEq),
            (b"..=", DotDotEq),
            (b"==", EqEq),
            (b"=>", FatArrow),
            (b"!=", Ne),
            (b"->", Arrow),
            (b"::", ColonColon),
            (b"..", DotDot),
            (b"+=", PlusEq),
            (b"-=", MinusEq),
            (b"*=", StarEq),
            (b"/=", SlashEq),
            (b"%=", PercentEq),
            (b"^=", CaretEq),
            (b"(", LParen),
            (b")", RParen),
            (b"{", LBrace),
            (b"}", RBrace),
            (b"[", LBracket),
            (b"]", RBracket),
            (b",", Comma),
            (b";", Semi),
            (b":", Colon),
            (b".", Dot),
            (b"=", Eq),
            (b"<", Lt),
            (b">", Gt),
            (b"&", Amp),
            (b"|", Pipe),
            (b"+", Plus),
            (b"-", Minus),
            (b"*", Star),
            (b"/", Slash),
            (b"%", Percent),
            (b"^", Caret),
            (b"!", Bang),
            (b"?", Question),
            (b"@", At),
            (b"#", Hash),
        ];
        // the longest mark that starts here, found by its first two or three
        // bytes rather than by trying every mark in turn
        let at = |i: usize| rest.get(i).copied().unwrap_or(0);
        let found: Option<(usize, Kind)> = match (at(0), at(1), at(2)) {
            (b'=', b'=', b'=') => Some((3, EqEqEq)),
            (b'=', b'=', b'>') => Some((3, Implies)),
            (b'!', b'=', b'=') => Some((3, NeEq)),
            (b'.', b'.', b'=') => Some((3, DotDotEq)),
            (b'=', b'=', _) => Some((2, EqEq)),
            (b'=', b'>', _) => Some((2, FatArrow)),
            (b'!', b'=', _) => Some((2, Ne)),
            (b'-', b'>', _) => Some((2, Arrow)),
            (b':', b':', _) => Some((2, ColonColon)),
            (b'.', b'.', _) => Some((2, DotDot)),
            (b'+', b'=', _) => Some((2, PlusEq)),
            (b'-', b'=', _) => Some((2, MinusEq)),
            (b'*', b'=', _) => Some((2, StarEq)),
            (b'/', b'=', _) => Some((2, SlashEq)),
            (b'%', b'=', _) => Some((2, PercentEq)),
            (b'^', b'=', _) => Some((2, CaretEq)),
            (c, _, _) => TABLE
                .iter()
                .find(|(text, _)| text.len() == 1 && text[0] == c)
                .map(|(_, k)| (1, *k)),
        };
        if let Some((len, kind)) = found {
            self.pos += len;
            self.push(kind, start);
            return;
        }
        // Text that is nothing in Proverb: take all of it that touches.
        while let Some(c) = self.char_here() {
            let known = c.is_ascii_whitespace()
                || is_ident_start(c)
                || c.is_ascii_digit()
                || (c.is_ascii() && TABLE.iter().any(|(t, _)| t[0] == c as u8))
                || matches!(c, '"' | '\'');
            if known && self.pos > start {
                break;
            }
            self.pos += c.len_utf8();
            if known {
                break;
            }
        }
        let span = Span::new(start as u32, self.pos as u32);
        let written = &self.text[start..self.pos];
        let mut d = Diagnostic::new(
            codes::NOT_PROVERB_TEXT,
            format!("`{written}` means nothing in Proverb"),
            span,
            "not part of the language",
        );
        if written == "$" || written == "~" || written == "`" || written == "\\" {
            d = d.note("no operator or name is written with this character");
        }
        self.error(d);
        self.push(Kind::Unknown, start);
    }
}

/// Where the template that opens at `start` ends: after its closing
/// backtick, or, if it is never closed, at the end of the text.
pub fn template_end(bytes: &[u8], start: usize) -> Result<usize, usize> {
    let mut pos = start + 1;
    while pos < bytes.len() {
        match bytes[pos] {
            b'`' => return Ok(pos + 1),
            b'$' if bytes.get(pos + 1) == Some(&b'(') => pos = splice_end(bytes, pos + 1)?,
            _ => pos += 1,
        }
    }
    Err(bytes.len())
}

/// Where the splice whose `(` is at `open` ends: after its `)`.
pub fn splice_end(bytes: &[u8], open: usize) -> Result<usize, usize> {
    let mut depth = 0usize;
    let mut pos = open;
    while pos < bytes.len() {
        match bytes[pos] {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(pos + 1);
                }
            }
            b'`' => {
                pos = template_end(bytes, pos)?;
                continue;
            }
            b'"' => {
                pos += 1;
                while pos < bytes.len() && bytes[pos] != b'"' {
                    pos += if bytes[pos] == b'\\' { 2 } else { 1 };
                }
            }
            b'/' if bytes.get(pos + 1) == Some(&b'/') => {
                while pos < bytes.len() && bytes[pos] != b'\n' {
                    pos += 1;
                }
                continue;
            }
            _ => {}
        }
        pos += 1;
    }
    Err(bytes.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(text: &str) -> Vec<Kind> {
        let lexed = lex(text);
        assert!(lexed.diags.is_empty(), "{:?}", lexed.diags);
        lexed.toks.iter().map(|t| t.kind).collect()
    }

    #[test]
    fn numbers_ranges_and_calls_on_numbers() {
        use Kind::*;
        assert_eq!(kinds("1.5"), [Float, Eof]);
        assert_eq!(kinds("1..5"), [Int, DotDot, Int, Eof]);
        assert_eq!(
            kinds("1.max(2)"),
            [Int, Dot, Ident, LParen, Int, RParen, Eof]
        );
        assert_eq!(
            kinds("7u32 0x_ff 1e9 2.5e-3f64 1f32"),
            [Int, Int, Float, Float, Float, Eof]
        );
    }

    #[test]
    fn operators_take_the_longest_text_except_the_four_that_double() {
        use Kind::*;
        assert_eq!(
            kinds("a === b ==> c !== d"),
            [Ident, EqEqEq, Ident, Implies, Ident, NeEq, Ident, Eof]
        );
        assert_eq!(kinds("a <==> b"), [Ident, Lt, Implies, Ident, Eof]);
        assert_eq!(
            kinds("a >>= b || c"),
            [Ident, Gt, Gt, Eq, Ident, Pipe, Pipe, Ident, Eof]
        );
    }

    #[test]
    fn strings_and_comments() {
        use Kind::*;
        assert_eq!(
            kinds(r#""a\n\"b" r"\d" b"\xff" f"{n}" 'x' '\'' b'\n'"#),
            [Str, Str, Str, Str, Char, Char, Char, Eof]
        );
        let lexed = lex("a // one\nb //~ two");
        assert_eq!(lexed.comments.len(), 2);
        assert_eq!(lexed.toks.len(), 3);
    }

    #[test]
    fn templates_are_one_token_each() {
        use Kind::*;
        assert_eq!(kinds("`{ let x = $e; x * x }`"), [Template, Eof]);
        // a splice is ordinary code, with templates and strings of its own
        assert_eq!(kinds("`a $(f(`b`, \")`\")) c` d"), [Template, Ident, Eof]);
        assert_eq!(lex("`open").diags[0].code, codes::UNCLOSED_LITERAL);
    }

    #[test]
    fn every_byte_is_in_a_token_a_comment_or_white_space() {
        let text = "fn f<'a>(x: &'a str) { \"open\n $$ 0x 1.5u8 '\\q' }";
        let lexed = lex(text);
        let mut at = 0;
        for t in &lexed.toks {
            assert!(t.start as usize >= at && t.end >= t.start);
            assert!(text[at..t.start as usize].trim().is_empty());
            at = t.end as usize;
        }
        assert_eq!(at, text.len());
        let codes: Vec<u16> = lexed.diags.iter().map(|d| d.code.0).collect();
        // the second lifetime is not reported again
        assert_eq!(codes, [5, 2, 1, 4, 4, 3]);
    }
}
