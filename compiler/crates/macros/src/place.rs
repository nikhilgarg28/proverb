//! Where a template places each of its splices, read from the text around
//! it, and whether a value may be placed there (`macro.template.splice`,
//! `macro.template.fragment`, `macro.value.var`).
//!
//! A template is parsed in its category where the macro is declared; a
//! splice's value is known only when the macro runs. These checks are the
//! ones that need both: the kind of the value and the position of the
//! splice. They read the position from the text before and after the
//! splice, which is enough for the positions the rules name.

/// The kind of sequence or position a splice is in.
#[derive(Clone, Debug, PartialEq)]
pub enum Position {
    /// in a block: statements, or an expression
    Statements,
    Items,
    Fields,
    Inits,
    Variants,
    Arms,
    Elems,
    Params,
    Args,
    /// where a declaration or a member is named
    Name,
    /// where a variable is declared; a parameter's declared type
    Binder(Option<String>),
    /// where a type is expected
    Type,
    /// anything else, or the template's own category at its top level
    Other,
}

impl Position {
    /// What a sequence of this position is called.
    pub fn noun(&self) -> &'static str {
        match self {
            Position::Statements => "statements",
            Position::Items => "declarations",
            Position::Fields => "fields",
            Position::Inits => "field initializers",
            Position::Variants => "variants",
            Position::Arms => "match arms",
            Position::Elems => "elements",
            Position::Params => "parameters",
            Position::Args => "arguments",
            _ => "code",
        }
    }

    /// The position of a sequence of a fragment type.
    fn of_fragment(kind: &str) -> Option<Position> {
        Some(match kind {
            "Stmts" => Position::Statements,
            "Items" => Position::Items,
            "Fields" => Position::Fields,
            "Inits" => Position::Inits,
            "Variants" => Position::Variants,
            "Arms" => Position::Arms,
            "Elems" => Position::Elems,
            "Params" => Position::Params,
            "Args" => Position::Args,
            _ => return None,
        })
    }
}

/// The last token of `t`: a word, or the punctuation that ends it.
fn last_token(t: &str) -> &str {
    let t = t.trim_end();
    for p in ["->", "=>", "::", "&mut"] {
        if t.ends_with(p) {
            return &t[t.len() - p.len()..];
        }
    }
    let word: usize = t
        .chars()
        .rev()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .map(char::len_utf8)
        .sum();
    if word > 0 {
        return &t[t.len() - word..];
    }
    match t.chars().last() {
        Some(c) => &t[t.len() - c.len_utf8()..],
        None => "",
    }
}

/// The innermost bracket left open in `t`, and the text before it.
fn open_bracket(t: &str) -> Option<(char, &str)> {
    let mut stack: Vec<(char, usize)> = Vec::new();
    let mut in_str = false;
    let mut prev = ' ';
    for (i, c) in t.char_indices() {
        if in_str {
            if c == '"' && prev != '\\' {
                in_str = false;
            }
        } else {
            match c {
                '"' => in_str = true,
                '(' | '[' | '{' => stack.push((c, i)),
                ')' | ']' | '}' => {
                    stack.pop();
                }
                _ => {}
            }
        }
        prev = c;
    }
    stack.last().map(|&(c, i)| (c, &t[..i]))
}

/// The sequence a `{` opens, from the text before it.
fn brace(before: &str) -> Position {
    // the head of what the brace belongs to, from its last `;`, `{` or `}`
    let head = before
        .rsplit([';', '{', '}'])
        .next()
        .unwrap_or("")
        .trim();
    let first = head
        .split_whitespace()
        .find(|w| !matches!(*w, "pub" | "pub(mod)" | "pub(crate)"));
    match first {
        Some("struct") => Position::Fields,
        Some("enum") => Position::Variants,
        Some("impl") | Some("trait") | Some("mod") => Position::Items,
        Some("match") => Position::Arms,
        _ => {
            // `Name {`: a struct literal's initializers
            let last = last_token(head);
            // a name written, or placed (a type placed as `$t { .. }`)
            let is_name = last
                .chars()
                .next()
                .is_some_and(|c| c.is_uppercase() || c == '\u{A78F}')
                && !head.contains("fn ")
                && !head.contains("->");
            if is_name {
                Position::Inits
            } else {
                Position::Statements
            }
        }
    }
}

/// Where splice `k` of a template with these pieces is: the text before it
/// is the pieces up to `k`, with a placeholder for each splice between.
pub fn position(pieces: &[String], k: usize) -> Position {
    let mut before = String::new();
    for (i, p) in pieces.iter().take(k + 1).enumerate() {
        if i > 0 {
            before.push_str(" \u{A78F} ");
        }
        before.push_str(p);
    }
    let after = pieces
        .get(k + 1)
        .map(String::as_str)
        .unwrap_or("")
        .trim_start();
    let prev = last_token(&before);
    match prev {
        "fn" | "struct" | "enum" | "trait" | "type" | "mod" | "." | "::" => {
            return Position::Name;
        }
        "let" | "mut" | "for" | "|" => return Position::Binder(None),
        ":" | "->" | "as" | "&" | "&mut" | "impl" => return Position::Type,
        _ => {}
    }
    let bracket = open_bracket(&before);
    // `( .., $p: T` declares a parameter
    if (prev == "(" || prev == ",")
        && after.starts_with(':')
        && !after.starts_with("::")
        && let Some(('(', head)) = bracket
        && last_token(head)
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_')
        && head
            .trim_end()
            .rsplit(char::is_whitespace)
            .nth(1)
            .map(str::trim)
            == Some("fn")
    {
        let ty: String = {
            let mut depth = 0i32;
            let mut out = String::new();
            for c in after[1..].chars() {
                match c {
                    '(' | '[' | '<' | '{' => depth += 1,
                    ')' | ']' | '>' | '}' if depth == 0 => break,
                    ')' | ']' | '>' | '}' => depth -= 1,
                    ',' if depth == 0 => break,
                    _ => {}
                }
                out.push(c);
            }
            out.trim().to_string()
        };
        return Position::Binder(Some(ty));
    }
    // a sequence begins after its bracket or after a separator
    let starts = matches!(prev, "{" | "(" | "[" | ";" | "," | "}" | "");
    if !starts {
        return Position::Other;
    }
    match bracket {
        Some(('{', head)) => brace(head),
        Some(('(', head)) => {
            let h = head.trim_end();
            let callee = last_token(h);
            if h.rsplit(char::is_whitespace).nth(1).map(str::trim) == Some("fn")
                && callee.chars().all(|c| c.is_alphanumeric() || c == '_')
            {
                Position::Params
            } else {
                Position::Args
            }
        }
        Some(('[', _)) => Position::Elems,
        _ => Position::Other,
    }
}

/// Whether `t` is an identifier.
fn is_identifier(t: &str) -> bool {
    crate::names::is_identifier(t)
}

/// Why a value of the kind `kind` (the last name of its type: `Type`,
/// `Fields`, `Expr` ..) cannot be placed at splice `k`, if it cannot. A
/// name is the text of a string placed there.
pub fn misplaced(pieces: &[String], k: usize, kind: &str, name: Option<&str>) -> Option<String> {
    let at = position(pieces, k);
    if let Some(n) = name {
        if matches!(at, Position::Name | Position::Binder(_)) && !is_identifier(n) {
            return Some(format!(
                "`{n}` is not an identifier, so it cannot name a declaration or a variable"
            ));
        }
        return None;
    }
    // a type names what is built or called after it: `T { .. }`, `T::f`
    let after = pieces
        .get(k + 1)
        .map(String::as_str)
        .unwrap_or("")
        .trim_start();
    let as_path = after.starts_with('{') || after.starts_with("::") || after.starts_with('(');
    if kind == "Type"
        && !as_path
        && matches!(
            at,
            Position::Statements | Position::Args | Position::Elems | Position::Inits
        )
    {
        return Some(format!(
            "a Type cannot be placed where an expression is expected: here, among {}",
            at.noun()
        ));
    }
    if let Some(wanted) = Position::of_fragment(kind)
        && at != Position::Other
        && !matches!(at, Position::Name | Position::Binder(_) | Position::Type)
        && at != wanted
        // statements may end in an expression, and arguments are expressions
        && !(wanted == Position::Elems && at == Position::Args)
        && !(wanted == Position::Args && at == Position::Elems)
    {
        return Some(format!(
            "`{kind}` cannot be placed where {} are expected",
            at.noun()
        ));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(t: &[&str]) -> Vec<String> {
        t.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn positions() {
        let fields = p(&["impl S { fn odd() { ", " } }"]);
        assert_eq!(position(&fields, 0), Position::Statements);
        assert_eq!(position(&p(&["struct S { ", " }"]), 0), Position::Fields);
        assert_eq!(position(&p(&["impl S { ", " }"]), 0), Position::Items);
        assert_eq!(position(&p(&["fn ", "(&self) {}"]), 0), Position::Name);
        assert_eq!(
            position(&p(&["{ let ", " = 1; }"]), 0),
            Position::Binder(None)
        );
        assert_eq!(
            position(
                &p(&["impl S { fn odd(&self, ", ": &Self) -> bool { true } }"]),
                0
            ),
            Position::Binder(Some("&Self".into()))
        );
        assert_eq!(position(&p(&["f(", ", 1)"]), 0), Position::Args);
        assert_eq!(position(&p(&["fn f(", ") {}"]), 0), Position::Params);
        assert_eq!(position(&p(&["match x { ", " }"]), 0), Position::Arms);
        assert_eq!(position(&p(&["P { ", " }"]), 0), Position::Inits);
        assert_eq!(
            position(&p(&["fn f() -> Self { ", " { ", " } }"]), 1),
            Position::Inits
        );
        assert_eq!(position(&p(&["let x: ", " = 1;"]), 0), Position::Type);
        assert_eq!(position(&p(&["", " + ", ""]), 1), Position::Other);
    }

    #[test]
    fn misplacements() {
        let t = p(&["impl S { fn f() -> u32 { ", " } }"]);
        assert!(misplaced(&t, 0, "Type", None).is_some());
        assert!(misplaced(&t, 0, "Expr", None).is_none());
        assert!(
            misplaced(&t, 0, "Fields", None)
                .unwrap()
                .contains("statements")
        );
        assert!(misplaced(&t, 0, "Stmts", None).is_none());
        let lit = p(&["impl S { fn f() -> Self { ", " { x: 1 } } }"]);
        assert!(misplaced(&lit, 0, "Type", None).is_none());
        let n = p(&["fn ", "(&self) {}"]);
        assert!(misplaced(&n, 0, "", Some("get-x")).is_some());
        assert!(misplaced(&n, 0, "", Some("get_x")).is_none());
    }
}
