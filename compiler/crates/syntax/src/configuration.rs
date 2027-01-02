//! Explicit configuration inputs and selection over parsed source.

use crate::codes::{
    BAD_CONFIGURATION, BYTE_DERIVE, OLD_SPELLING, REPR, SIGNATURE_GATE, UNKNOWN_ATTRIBUTE,
};
use crate::lex::{Tok, lex};
use crate::tree::Elem;
use crate::{Diagnostic, Kind, Node, Parsed, Span, Tree};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    Flag(String),
    Value(String, String),
}

#[derive(Clone, Debug)]
pub enum Predicate {
    Literal(bool),
    Atom(Atom),
    All(Vec<Predicate>),
    Any(Vec<Predicate>),
    Not(Box<Predicate>),
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct Configuration {
    pub declared: BTreeSet<Atom>,
    pub enabled: BTreeSet<Atom>,
}

impl Configuration {
    pub fn evaluate<'a>(&self, predicate: &'a Predicate) -> Result<bool, &'a Atom> {
        fn eval<'a>(c: &Configuration, p: &'a Predicate) -> Result<bool, &'a Atom> {
            match p {
                Predicate::Literal(b) => Ok(*b),
                Predicate::Atom(atom) if c.declared.contains(atom) => Ok(c.enabled.contains(atom)),
                Predicate::Atom(atom) => Err(atom),
                Predicate::Not(child) => Ok(!eval(c, child)?),
                Predicate::All(children) => {
                    let mut selected = true;
                    for child in children {
                        selected &= eval(c, child)?;
                    }
                    Ok(selected)
                }
                Predicate::Any(children) => {
                    let mut selected = false;
                    for child in children {
                        selected |= eval(c, child)?;
                    }
                    Ok(selected)
                }
            }
        }
        eval(self, predicate)
    }
}

struct Tokens<'a> {
    text: &'a str,
    tokens: &'a [Tok],
    at: usize,
}

impl<'a> Tokens<'a> {
    fn kind(&self) -> Kind {
        self.tokens.get(self.at).map_or(Kind::Eof, |t| t.kind)
    }

    fn take(&mut self, kind: Kind) -> Option<&'a str> {
        if self.kind() != kind || kind == Kind::Eof {
            return None;
        }
        let token = self.tokens[self.at];
        self.at += 1;
        Some(&self.text[token.start as usize..token.end as usize])
    }

    fn require(&mut self, kind: Kind) -> Result<(), String> {
        self.take(kind)
            .map(|_| ())
            .ok_or_else(|| format!("expected {}", kind.describe()))
    }

    fn predicate(&mut self, depth: usize) -> Result<Predicate, String> {
        if depth >= 128 {
            return Err("configuration predicate is nested too deeply".into());
        }
        if self.take(Kind::True).is_some() {
            return Ok(Predicate::Literal(true));
        }
        if self.take(Kind::False).is_some() {
            return Ok(Predicate::Literal(false));
        }
        let name = self
            .take(Kind::Ident)
            .ok_or("expected a configuration predicate")?;
        if self.take(Kind::Eq).is_some() {
            let value = self
                .take(Kind::Str)
                .ok_or("expected a string configuration value")?;
            return Ok(Predicate::Atom(Atom::Value(
                name.into(),
                decode_string(value)?,
            )));
        }
        if self.take(Kind::LParen).is_none() {
            return Ok(Predicate::Atom(Atom::Flag(name.into())));
        }
        let mut children = Vec::new();
        while self.kind() != Kind::RParen {
            children.push(self.predicate(depth + 1)?);
            if self.take(Kind::Comma).is_none() {
                break;
            }
        }
        self.require(Kind::RParen)?;
        match name {
            "all" => Ok(Predicate::All(children)),
            "any" => Ok(Predicate::Any(children)),
            "not" if children.len() == 1 => Ok(Predicate::Not(Box::new(children.remove(0)))),
            "not" => Err("not takes exactly one configuration predicate".into()),
            _ => Err(format!("unknown configuration operator {name:?}")),
        }
    }
}

pub fn decode_string(text: &str) -> Result<String, String> {
    if let Some(prefix) = text.strip_prefix('r')
        && let Some((hashes, rest)) = prefix.split_once('"')
        && hashes.bytes().all(|b| b == b'#')
        && let Some(rest) = rest.strip_suffix(hashes).and_then(|s| s.strip_suffix('"'))
    {
        return Ok(rest.into());
    }
    let contents = text
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or("expected an ordinary or raw string")?;
    let mut chars = contents.chars();
    let mut out = String::new();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        out.push(match chars.next().ok_or("incomplete escape")? {
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => '\0',
            '\\' => '\\',
            '"' => '"',
            '\'' => '\'',
            'x' => {
                let high = chars
                    .next()
                    .and_then(|c| c.to_digit(16))
                    .ok_or("invalid hex escape")?;
                let low = chars
                    .next()
                    .and_then(|c| c.to_digit(16))
                    .ok_or("invalid hex escape")?;
                char::from_u32(high * 16 + low).ok_or("invalid hex escape")?
            }
            'u' => {
                if chars.next() != Some('{') {
                    return Err("invalid Unicode escape".into());
                }
                let digits: String = chars.by_ref().take_while(|&c| c != '}').collect();
                u32::from_str_radix(&digits, 16)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or("invalid Unicode escape")?
            }
            _ => return Err("invalid string escape".into()),
        });
    }
    Ok(out)
}

pub fn parse_predicate(text: &str) -> Result<Predicate, String> {
    let lexed = lex(text);
    if let Some(d) = lexed.diags.first() {
        return Err(d.message.clone());
    }
    let mut cursor = Tokens {
        text,
        tokens: &lexed.toks,
        at: 0,
    };
    let p = cursor.predicate(0)?;
    if cursor.kind() != Kind::Eof {
        return Err("unexpected token after configuration predicate".into());
    }
    Ok(p)
}

pub(crate) fn parse_cfg_arguments(text: &str) -> Result<Predicate, String> {
    let lexed = lex(text);
    let mut tokens = Tokens {
        text,
        tokens: &lexed.toks,
        at: 0,
    };
    let p = tokens.predicate(0)?;
    tokens.take(Kind::Comma);
    if tokens.kind() != Kind::Eof {
        return Err("expected one configuration predicate".into());
    }
    Ok(p)
}

struct Selector<'a> {
    text: &'a str,
    configuration: &'a Configuration,
    elems: Vec<Elem>,
    diags: Vec<Diagnostic>,
    /// the attribute being read has a `cfg`, written or supplied
    saw_cfg: bool,
    place: Place,
    /// the node entered next is the `else` of an `if` whose test begins with
    /// `cfg!`
    after_cfg: bool,
}

/// What a form is part of, not looking past the nearest declaration.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    /// What a declaration says to its users: anything but the two below.
    Signature,
    /// The value of a `const` or a `static`.
    Value,
    /// The body of a function.
    Body,
}

/// What configuration makes of an `if` in a body (`cfg.helpers`).
#[derive(Clone, Copy, PartialEq)]
enum Branch {
    First,
    Else,
}

/// The `cfg!`s that the test of an `if` begins with, an operand of a `&&`
/// for each, and whether they are the whole test. `!cfg!(p)` counts, as
/// `cfg!(not(p))`.
fn leading_cfgs(test: Node<'_>) -> (Vec<(Node<'_>, bool)>, bool) {
    fn inside(mut n: Node<'_>) -> Node<'_> {
        while n.kind() == Kind::ParenExpr
            && let Some(e) = n.children().find(|c| !c.is_token())
        {
            n = e;
        }
        n
    }
    fn cfg(n: Node<'_>) -> Option<(Node<'_>, bool)> {
        match n.kind() {
            Kind::CfgExpr => Some((n, true)),
            Kind::PrefixExpr if n.child(Kind::Bang).is_some() => {
                let e = inside(n.children().find(|c| !c.is_token())?);
                (e.kind() == Kind::CfgExpr).then_some((e, false))
            }
            _ => None,
        }
    }
    let mut found = vec![];
    // the operands still to look at, the next one last
    let mut rest = vec![test];
    while let Some(n) = rest.pop() {
        let n = inside(n);
        // `&&` is two tokens
        let and = n.children().filter(|c| c.kind() == Kind::Amp).count() == 2;
        if n.kind() == Kind::BinExpr && and {
            let operands = rest.len();
            rest.extend(n.children().filter(|c| !c.is_token()));
            rest[operands..].reverse();
        } else if let Some(leading) = cfg(n) {
            found.push(leading);
        } else {
            return (found, false);
        }
    }
    (found, true)
}

/// What a `cfg` at this position would gate inside a signature
/// (`cfg.placement`, RFC 0050 C1′): a declaration that is selected is the
/// one written.
fn signature_part(
    kind: Kind,
    attributed: bool,
    parent: Option<Kind>,
    grandparent: Option<Kind>,
    place: Place,
) -> Option<&'static str> {
    if attributed {
        return match parent {
            Some(Kind::TupleType | Kind::FnType) if place != Place::Body => {
                Some("an element of a type")
            }
            _ => None,
        };
    }
    match kind {
        Kind::Param | Kind::SelfParam => Some("a parameter"),
        Kind::GenericParam | Kind::ConstParam => Some("a generic parameter"),
        Kind::Field | Kind::TupleField => Some("a field"),
        Kind::Variant => Some("a variant"),
        _ if parent == Some(Kind::ItemList) && grandparent == Some(Kind::TraitItem) => {
            Some("a member of a trait")
        }
        _ => None,
    }
}

impl Selector<'_> {
    fn error(&mut self, span: Span, message: String) {
        self.diags.push(
            Diagnostic::new(BAD_CONFIGURATION, message, span, "invalid configuration").help(
                "Use declared flags and values and check the predicate's spelling and arguments.",
            ),
        );
    }

    fn signature_gate(&mut self, span: Span, label: impl Into<String>) {
        self.diags.push(
            Diagnostic::new(
                SIGNATURE_GATE,
                "configuration cannot change a signature",
                span,
                label,
            )
            .note(
                "configuration selects whole declarations: one that is \
                 selected is the one written",
            )
            .help(
                "gate the whole declaration instead, and write it once for \
                 each configuration",
            ),
        );
    }

    fn evaluate(&mut self, p: &Predicate, span: Span) -> bool {
        self.configuration.evaluate(p).unwrap_or_else(|atom| {
            let option = match atom {
                Atom::Flag(name) => name.clone(),
                Atom::Value(key, value) => format!("{key} = {value:?}"),
            };
            self.error(span, format!("unknown configuration option `{option}`"));
            false
        })
    }

    fn attribute(
        &mut self,
        tokens: &mut Tokens<'_>,
        span: Span,
        active: bool,
        depth: usize,
        position: Kind,
    ) -> Result<bool, String> {
        if depth >= 128 {
            return Err("conditional attribute is nested too deeply".into());
        }
        let begin = tokens.at;
        let name = tokens
            .take(Kind::Ident)
            .ok_or("expected an attribute name")?;
        let name_span = {
            let t = &tokens.tokens[begin];
            Span::new(span.start + t.start, span.start + t.end)
        };
        match name {
            "cfg" | "cfg_attr" => {
                tokens.require(Kind::LParen)?;
                let p = tokens.predicate(0)?;
                let selected = self.evaluate(&p, span);
                if name == "cfg" {
                    self.saw_cfg = true;
                    tokens.take(Kind::Comma);
                    tokens.require(Kind::RParen)?;
                    Ok(!active || selected)
                } else {
                    tokens.require(Kind::Comma)?;
                    let mut keep = true;
                    while tokens.kind() != Kind::RParen {
                        // Nested attributes must still be syntactically and semantically valid.
                        keep &=
                            self.attribute(tokens, span, active && selected, depth + 1, position)?;
                        if tokens.take(Kind::Comma).is_none() {
                            break;
                        }
                    }
                    tokens.require(Kind::RParen)?;
                    Ok(keep)
                }
            }
            "derive" => {
                let start = tokens.tokens[begin].start;
                tokens.require(Kind::LParen)?;
                let mut nesting = 1;
                while nesting != 0 {
                    match tokens.kind() {
                        Kind::LParen => nesting += 1,
                        Kind::RParen => nesting -= 1,
                        Kind::Eof => return Err("unclosed derive attribute".into()),
                        _ => {}
                    }
                    tokens.at += 1;
                }
                let end = tokens.tokens[tokens.at - 1].end;
                if !matches!(
                    position,
                    Kind::StructItem | Kind::EnumItem | Kind::UnionItem
                ) {
                    return Err("derive applies to a type declaration".into());
                }
                let text = &tokens.text[start as usize..end as usize];
                let parsed = crate::parse_module(&format!("#[{text}] struct CfgDerive;"));
                if let Some(diagnostic) = parsed.diags.first() {
                    return Err(diagnostic.message.clone());
                }
                if active {
                    let derive = parsed
                        .tree
                        .root()
                        .child(Kind::StructItem)
                        .and_then(|n| n.child(Kind::Bounds))
                        .ok_or("expected a derive attribute")?;
                    let base = self.elems.len() as u32;
                    for e in
                        &parsed.tree.flat()[derive.index() as usize..derive.end_index() as usize]
                    {
                        self.elems.push(Elem {
                            kind: e.kind,
                            start: span.start + start + e.start.saturating_sub(2),
                            end: span.start + start + e.end.min(end - start + 2).saturating_sub(2),
                            next: base + e.next - derive.index(),
                        });
                    }
                }
                Ok(true)
            }
            "ignore" | "model" => {
                let (help, note) = if name == "ignore" {
                    (
                        "write `#[test(ignore)]` in place of `#[test]` and `#[ignore]`, \
                         or `#[test(ignore = \"reason\")]` to give a reason",
                        "an ignored test is a `test` with `ignore` among its arguments",
                    )
                } else {
                    (
                        "write `#[derive(Model(derive(..)))]`, with the derives of the \
                         model inside `Model`",
                        "the derives of a structural model are arguments of `Model`",
                    )
                };
                self.diags.push(
                    Diagnostic::new(
                        OLD_SPELLING,
                        format!("`#[{name}]` is no longer an attribute"),
                        name_span,
                        "not written so",
                    )
                    .note(note)
                    .help(help),
                );
                Self::skip_payload(tokens)?;
                Ok(true)
            }
            "test" | "path" | "decreases" | "check" | "decidable" | "repr" | "attr"
            | "instruction" => {
                if depth > 0 && !matches!(name, "path" | "test") {
                    return Err(format!("unsupported conditional attribute `{name}`"));
                }
                // Consume the payload of an ordinary attribute. Preserve its token
                // spans when `cfg_attr` copies it into the selected tree.
                Self::skip_payload(tokens)?;
                let payload = &tokens.tokens[begin + 1..tokens.at];
                let string_value = |payload: &[Tok]| {
                    matches!(
                        payload,
                        [
                            Tok { kind: Kind::Eq, .. },
                            Tok {
                                kind: Kind::Str,
                                ..
                            }
                        ]
                    )
                };
                match name {
                    "test" if !test_arguments(tokens.text, payload) => {
                        return Err(
                            "test takes no arguments but `ignore` or `ignore = \"reason\"`".into(),
                        );
                    }
                    "path" if !string_value(payload) => {
                        return Err("path expects one string value".into());
                    }
                    "path" if active && !position.is_module_declaration() => {
                        return Err("path applies to a module".into());
                    }
                    "repr" => {
                        if let Err((message, help)) = representation(tokens.text, payload, position)
                        {
                            if active {
                                self.diags.push(
                                    Diagnostic::new(
                                        REPR,
                                        message,
                                        name_span,
                                        "this layout does not fit the declaration",
                                    )
                                    .help(help),
                                );
                            }
                            return Ok(true);
                        }
                    }
                    _ => {}
                }
                if active {
                    self.emit_attribute(&tokens.tokens[begin..tokens.at], span.start);
                }
                if name == "test" && active {
                    Ok(self.evaluate(&Predicate::Atom(Atom::Flag("test".into())), span))
                } else {
                    Ok(true)
                }
            }
            _ => {
                // `syntax.attr`: the attributes are a closed set.
                self.diags.push(
                    Diagnostic::new(
                        UNKNOWN_ATTRIBUTE,
                        format!("unknown attribute `{name}`"),
                        name_span,
                        "not an attribute of Proverb",
                    )
                    .note(
                        "the attributes are `derive`, `cfg`, `cfg_attr`, `test`, `path`, \
                         `decreases`, `decidable`, `check`, `repr`, `attr` and `instruction`",
                    ),
                );
                Self::skip_payload(tokens)?;
                Ok(true)
            }
        }
    }

    /// Move past an attribute's payload, up to the `,` or bracket that ends it.
    fn skip_payload(tokens: &mut Tokens<'_>) -> Result<(), String> {
        let mut delimiters = Vec::new();
        loop {
            let kind = tokens.kind();
            match kind {
                Kind::Comma | Kind::RParen | Kind::RBracket if delimiters.is_empty() => {
                    return Ok(());
                }
                Kind::LParen => delimiters.push(Kind::RParen),
                Kind::LBracket => delimiters.push(Kind::RBracket),
                Kind::LBrace => delimiters.push(Kind::RBrace),
                Kind::RParen | Kind::RBracket | Kind::RBrace => {
                    if delimiters.pop() != Some(kind) {
                        return Err("unbalanced attribute payload".into());
                    }
                }
                Kind::Eof => return Err("unclosed configuration attribute".into()),
                _ => {}
            }
            tokens.at += 1;
        }
    }

    fn emit_attribute(&mut self, tokens: &[Tok], offset: u32) {
        let i = self.elems.len();
        for token in tokens {
            let next = self.elems.len() as u32 + 2;
            self.elems.push(Elem {
                kind: token.kind,
                start: offset + token.start,
                end: offset + token.end,
                next,
            });
        }
        if let (Some(first), Some(last)) = (tokens.first(), tokens.last()) {
            let next = self.elems.len() as u32 + 1;
            self.elems.insert(
                i,
                Elem {
                    kind: Kind::Attr,
                    start: offset + first.start,
                    end: offset + last.end,
                    next,
                },
            );
        }
    }

    fn node(
        &mut self,
        node: Node<'_>,
        parent_selected: bool,
        parent: Option<Kind>,
        grandparent: Option<Kind>,
    ) -> bool {
        if parent_selected && parent == Some(Kind::File) && !needs_selection(node) {
            node.append_to(&mut self.elems);
            return true;
        }
        let after_cfg = std::mem::take(&mut self.after_cfg);
        let mut else_of_cfg = false;
        if self.place == Place::Body
            && node.kind() == Kind::IfExpr
            && node.child(Kind::Colon).is_none()
            && let Some((test, _, otherwise)) = node.conditional_parts()
        {
            if let Some(branch) = self.branch(test, otherwise.is_some() || after_cfg) {
                let start = self.elems.len();
                self.selected_branch(node, branch, parent_selected);
                if !parent_selected {
                    self.elems.truncate(start);
                }
                return parent_selected;
            }
            else_of_cfg = !leading_cfgs(test).0.is_empty();
        }
        let in_asm = parent == Some(Kind::Block) && grandparent == Some(Kind::AsmExpr);
        if in_asm
            && node.kind() == Kind::ExprStmt
            && let Some(e) = node.child(Kind::IfExpr)
            && self.selected_statements(e, parent_selected)
        {
            return true;
        }
        let i = self.elems.len();
        let span = node.span();
        let attributed = node.kind() == Kind::AttributedForm;
        if !attributed {
            self.elems.push(Elem {
                kind: node.kind(),
                start: span.start,
                end: span.end,
                next: 0,
            });
        }
        let outer_place = self.place;
        if node.kind() == Kind::Block && parent == Some(Kind::FnItem) {
            self.place = Place::Body;
        } else if matches!(parent, Some(Kind::ConstItem | Kind::StaticItem))
            && !(node.is_token() || node.kind().is_type_node())
        {
            self.place = Place::Value;
        } else if matches!(
            node.kind(),
            Kind::ModItem
                | Kind::FnItem
                | Kind::StructItem
                | Kind::EnumItem
                | Kind::UnionItem
                | Kind::TraitItem
                | Kind::ImplItem
                | Kind::TypeItem
                | Kind::ConstItem
                | Kind::StaticItem
                | Kind::PropItem
                | Kind::ForeignBlock
        ) {
            self.place = Place::Signature;
        }
        let mut selected = parent_selected;
        let mut test_marker = None;
        // a derive list seen so far, and whether a `cfg_attr` supplied it; the
        // parser reports a second list written directly
        let mut saw_derive: Option<bool> = None;
        let mut saw_repr = false;
        let mut saw_check = false;
        if node.kind() == Kind::CfgExpr {
            if self.place == Place::Signature {
                self.signature_gate(span, "`cfg!` in what a declaration says to its users");
            }
            match self.cfg_predicate(node) {
                Ok(p) => {
                    let value = self.evaluate(&p, span);
                    self.elems[i].kind = Kind::Lit;
                    self.elems.push(Elem {
                        kind: if value { Kind::True } else { Kind::False },
                        start: span.start,
                        end: span.end,
                        next: i as u32 + 2,
                    });
                }
                Err(error) => {
                    if !self.diags.iter().any(|d| {
                        d.code == BAD_CONFIGURATION
                            && d.primary.span.start >= span.start
                            && d.primary.span.end <= span.end
                    }) {
                        self.error(span, error);
                    }
                }
            }
        } else {
            let mut removed_child = false;
            for child in node.children() {
                if child.kind() == Kind::Attr {
                    let attr_span = child.span();
                    let text = child.text(self.text);
                    let lexed = lex(text);
                    let mut tokens = Tokens {
                        text,
                        tokens: &lexed.toks,
                        at: 0,
                    };
                    let start = self.elems.len();
                    self.saw_cfg = false;
                    let result = (|| {
                        tokens.require(Kind::Hash)?;
                        tokens.require(Kind::LBracket)?;
                        // Always inspect predicates even when a prior cfg is false.
                        let include =
                            self.attribute(&mut tokens, attr_span, true, 0, node.kind())?;
                        tokens.require(Kind::RBracket)?;
                        Ok::<_, String>(include)
                    })();
                    let mut index = start;
                    while let Some(elem) = self.elems.get(index) {
                        if elem.kind == Kind::Bounds && saw_derive.replace(true).is_some() {
                            self.error(attr_span, "a declaration has one derive list".into());
                        }
                        index = self.elems[index].next as usize;
                    }
                    let named = |name: &str| {
                        self.elems[start..].windows(2).any(|w| {
                            w[0].kind == Kind::Attr
                                && w[1].kind == Kind::Ident
                                && &self.text[w[1].start as usize..w[1].end as usize] == name
                        })
                    };
                    if named("test") {
                        test_marker = Some(attr_span);
                    }
                    if child.child(Kind::FieldCheck).is_some() && self.elems.len() > start {
                        let wrong = node.kind() != Kind::Field || node.proof_annotation().is_none();
                        if wrong || std::mem::replace(&mut saw_check, true) {
                            self.elems.truncate(start);
                            let (message, label, help) = if wrong {
                                (
                                    "`#[check]` needs a proof field",
                                    "this is not a proof field",
                                    "put the test before the field it proves, such as `#[check(n != 0)] h: @(n !== 0)`",
                                )
                            } else {
                                (
                                    "a proof field has one test",
                                    "a second `#[check]` here",
                                    "use one test that proves the whole proposition",
                                )
                            };
                            self.diags.push(
                                Diagnostic::new(BYTE_DERIVE, message, attr_span, label).help(help),
                            );
                        }
                    }
                    if attributed && self.elems.len() > start {
                        self.elems.truncate(start);
                        self.error(attr_span, "only cfg attributes apply to this form".into());
                    }
                    match result {
                        Ok(include) => selected &= include,
                        Err(error) => self.error(attr_span, error),
                    }
                    if self.saw_cfg
                        && let Some(part) =
                            signature_part(node.kind(), attributed, parent, grandparent, self.place)
                    {
                        self.signature_gate(attr_span, format!("gates {part}"));
                    }
                    // `#[decreases(e)]` keeps its measure as the parser
                    // read it, an expression over the parameters
                    // (`logic.fn.total`), `#[decidable(p)]` its name, and
                    // `#[repr(align(e))]` its alignment (`layout.repr.align`)
                    if self.elems.len() > start
                        && child
                            .child(Kind::Ident)
                            .is_some_and(|c| c.text(self.text) == "repr")
                        && std::mem::replace(&mut saw_repr, true)
                    {
                        self.diags.push(
                            Diagnostic::new(
                                REPR,
                                "a declaration has one `repr`",
                                attr_span,
                                "the second one",
                            )
                            .help("combine the layout and alignment in a single attribute"),
                        );
                    }
                    if self.elems.len() > start && child.children().any(|c| !c.is_token()) {
                        self.elems.truncate(start);
                        self.node(child, selected, Some(node.kind()), parent);
                    }
                } else if child.kind() == Kind::Comma && removed_child {
                    removed_child = false;
                } else {
                    if child.kind() == Kind::Bounds
                        && matches!(
                            node.kind(),
                            Kind::StructItem | Kind::EnumItem | Kind::UnionItem
                        )
                        && saw_derive.replace(saw_derive.unwrap_or(false)) == Some(true)
                    {
                        self.error(child.span(), "a declaration has one derive list".into());
                    }
                    self.after_cfg = else_of_cfg && child.kind() == Kind::IfExpr;
                    removed_child = !self.node(
                        child,
                        selected,
                        if attributed {
                            parent
                        } else {
                            Some(node.kind())
                        },
                        if attributed { grandparent } else { parent },
                    );
                    if removed_child && node.kind() == Kind::Block && parent == Some(Kind::AsmExpr)
                    {
                        // it may have the only jump to a label
                        self.left_out(child.span());
                    }
                    if attributed {
                        selected &= !removed_child;
                    } else if removed_child && node.kind() == Kind::ParenExpr {
                        self.elems[i].kind = Kind::TupleExpr;
                    }
                }
            }
        }
        if selected
            && let Some(marker) = test_marker
            && (node.kind() != Kind::FnItem
                || !(parent == Some(Kind::File)
                    || parent == Some(Kind::ItemList)
                        && grandparent.is_some_and(Kind::is_module_declaration)))
        {
            self.diags.push(
                Diagnostic::new(
                    BAD_CONFIGURATION,
                    "a test must be a module-level function",
                    marker,
                    "invalid `#[test]` placement",
                )
                .help("Place `#[test]` on a function declared directly in a module."),
            );
        }
        if !selected {
            if attributed
                && parent_selected
                && !matches!(
                    parent,
                    Some(
                        Kind::Args
                            | Kind::ArrayExpr
                            | Kind::TupleExpr
                            | Kind::ParenExpr
                            | Kind::TuplePat
                            | Kind::TupleStructPat
                            | Kind::TupleType
                            | Kind::FnType
                            | Kind::ReturnExpr
                            | Kind::BreakExpr
                            | Kind::RangeExpr
                    )
                )
            {
                self.error(span, "configuration removed a required form".into());
            }
            self.elems.truncate(i);
        } else if !attributed {
            self.elems[i].next = self.elems.len() as u32;
        }
        self.place = outer_place;
        selected
    }

    /// The predicate that `node`, a `cfg!`, has.
    fn cfg_predicate(&self, node: Node<'_>) -> Result<Predicate, String> {
        let text = node.text(self.text);
        text.split_once('(')
            .and_then(|(_, t)| t.strip_suffix(')'))
            .ok_or_else(|| "expected cfg!(predicate)".into())
            .and_then(parse_cfg_arguments)
    }

    /// The branch that stands for an `if` whose test begins with `cfg!`.
    /// `None` if the `if` stays as it is.
    fn branch(&self, test: Node<'_>, has_else: bool) -> Option<Branch> {
        let (cfgs, whole) = leading_cfgs(test);
        if cfgs.is_empty() {
            return None;
        }
        let mut holds = true;
        for (cfg, expected) in cfgs {
            let p = self.cfg_predicate(cfg).ok()?;
            holds &= self.configuration.evaluate(&p).ok()? == expected;
        }
        match holds {
            true => (whole && has_else).then_some(Branch::First),
            false => Some(Branch::Else),
        }
    }

    fn left_out(&mut self, span: Span) {
        let next = self.elems.len() as u32 + 1;
        self.token(Kind::LeftOut, span, next);
    }

    fn token(&mut self, kind: Kind, span: Span, next: u32) {
        self.elems.push(Elem {
            kind,
            start: span.start,
            end: span.end,
            next,
        });
    }

    /// Put the statements of the branch that is selected in the place of an
    /// `if` in asm code whose test is made of `cfg!`s alone (`asm.code`).
    /// Its braces stay as tokens, since they bound the scope of names.
    /// Returns whether `node` is such an `if`.
    fn selected_statements(&mut self, node: Node<'_>, selected: bool) -> bool {
        let Some((test, first, otherwise)) = node.conditional_parts() else {
            return false;
        };
        if node.child(Kind::Colon).is_some() || !leading_cfgs(test).1 {
            return false;
        }
        let Some(branch) = self.branch(test, true) else {
            return false;
        };
        let start = self.elems.len();
        let (kept, rest) = match branch {
            Branch::First => (Some(first), otherwise),
            Branch::Else => (otherwise, Some(first)),
        };
        if let Some(kept) = kept {
            if kept.kind() == Kind::IfExpr {
                if !self.selected_statements(kept, selected) {
                    self.elems.truncate(start);
                    return false;
                }
            } else {
                // a value in the braces is no statement
                let last = kept.children().filter(|c| !c.is_token()).last();
                if last.is_some_and(|e| {
                    e.kind() != Kind::LabelStmt
                        && e.child(Kind::Semi).is_none()
                        && e.child(Kind::IfExpr).is_none()
                }) {
                    return false;
                }
                for part in kept.children() {
                    let next = self.elems.len() as u32 + 1;
                    match part.kind() {
                        Kind::LBrace => self.token(Kind::BranchOpen, part.span(), next),
                        Kind::RBrace => self.token(Kind::BranchClose, part.span(), next),
                        _ => {
                            self.node(part, selected, Some(Kind::Block), Some(Kind::AsmExpr));
                        }
                    }
                }
            }
        }
        if let Some(rest) = rest {
            // what is wrong with its predicates is reported
            let at = self.elems.len();
            self.node(rest, false, Some(Kind::Block), Some(Kind::Block));
            self.elems.truncate(at);
            self.left_out(rest.span());
        }
        if !selected {
            self.elems.truncate(start);
        }
        true
    }

    /// Put the `branch` of an `if` in its place, as a block, with the text
    /// of what is left out.
    fn selected_branch(&mut self, node: Node<'_>, branch: Branch, selected: bool) {
        let i = self.elems.len();
        let span = node.span();
        let token = |kind, span: Span, next| Elem {
            kind,
            start: span.start,
            end: span.end,
            next,
        };
        let open = Span {
            end: span.start + 1,
            ..span
        };
        let close = Span {
            start: span.end - 1,
            ..span
        };
        self.elems.push(token(Kind::Block, span, 0));
        self.elems.push(token(Kind::LBrace, open, i as u32 + 2));
        let kept = match branch {
            Branch::First => 1,
            Branch::Else => 2,
        };
        let parts = node.children().filter(|c| !c.is_token());
        for (n, part) in parts.enumerate() {
            let other_tests = n == 0 && !leading_cfgs(part).1;
            let at = self.elems.len();
            self.after_cfg = n == 2;
            self.elems.push(token(Kind::ExprStmt, part.span(), 0));
            self.node(
                part,
                selected && n == kept,
                Some(Kind::ExprStmt),
                Some(Kind::Block),
            );
            let next = self.elems.len() as u32;
            self.elems[at].next = next;
            if n != kept {
                // only what is wrong with its predicates is of interest
                self.elems.truncate(at);
                if n != 0 || other_tests {
                    let left_out = token(Kind::LeftOut, part.span(), at as u32 + 1);
                    self.elems.push(left_out);
                }
            }
        }
        if node.children().filter(|c| !c.is_token()).count() <= kept {
            // `()`
            let at = self.elems.len() as u32;
            self.elems.push(token(Kind::ExprStmt, span, at + 4));
            self.elems.push(token(Kind::TupleExpr, span, at + 4));
            self.elems.push(token(Kind::LParen, open, at + 3));
            self.elems.push(token(Kind::RParen, close, at + 4));
        }
        let next = self.elems.len() as u32 + 1;
        self.elems.push(token(Kind::RBrace, close, next));
        self.elems[i].next = next;
    }
}

/// Attribute validation, conditional removal and cfg! evaluation are
/// local to their enclosing declaration. Scan a flat slice before
/// descending through a file or one of its top-level items.
fn needs_selection(node: Node<'_>) -> bool {
    node.elements().iter().any(|e| selection_kind(e.kind))
}

pub(crate) fn selection_kind(kind: Kind) -> bool {
    matches!(kind, Kind::Attr | Kind::AttributedForm | Kind::CfgExpr)
}

/// Produce a selected CST with source spans referring to the original text.
/// Parser diagnostics remain visible even for forms that selection removes.
pub fn select(parsed: Parsed, text: &str, configuration: &Configuration) -> Parsed {
    let ordinals = parsed
        .ordinals
        .unwrap_or_else(|| crate::identity::ordinals(&parsed.tree, text).into());
    if !needs_selection(parsed.tree.root()) {
        let mut diags = parsed.diags;
        diags.sort_by_key(|d| d.primary.span.start);
        return Parsed {
            tree: parsed.tree,
            diags,
            comments: parsed.comments,
            ordinals: Some(ordinals),
        };
    }
    let mut selector = Selector {
        text,
        configuration,
        elems: Vec::with_capacity(parsed.tree.len()),
        diags: parsed.diags,
        saw_cfg: false,
        place: Place::Signature,
        after_cfg: false,
    };
    selector.node(parsed.tree.root(), true, None, None);
    selector.diags.sort_by_key(|d| d.primary.span.start);
    Parsed {
        tree: Tree::new(selector.elems),
        diags: selector.diags,
        comments: parsed.comments,
        ordinals: Some(ordinals),
    }
}

/// Validate the outer shape here. Field sizes and visibility belong to
/// the type checker and may depend on declarations in other files.
fn representation(
    text: &str,
    payload: &[Tok],
    position: Kind,
) -> Result<(), (&'static str, &'static str)> {
    let word = |t: &Tok| &text[t.start as usize..t.end as usize];
    let forms = match position {
        Kind::EnumItem => {
            "use `#[repr(u8)]` or `#[repr(C, u8)]` on an enum, with the integer type of its tag"
        }
        _ => "use `#[repr(C)]`, `#[repr(transparent)]` or `#[repr(align(n))]` on a struct",
    };
    let [open, args @ .., end] = payload else {
        return Err(("`repr` needs a layout", forms));
    };
    if open.kind != Kind::LParen || end.kind != Kind::RParen {
        return Err(("`repr` needs a layout in parentheses", forms));
    }
    if args.first().is_some_and(|t| word(t) == "packed")
        || args
            .windows(2)
            .any(|ts| ts[0].kind == Kind::Comma && word(&ts[1]) == "packed")
    {
        return Err((
            "`packed` would leave fields unaligned",
            "store each unaligned field as an array of bytes",
        ));
    }
    let tag = |t: &Tok| {
        matches!(
            word(t),
            "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize"
        )
    };
    match args {
        [t] if tag(t) && position == Kind::EnumItem => Ok(()),
        [c, comma, t]
            if word(c) == "C"
                && comma.kind == Kind::Comma
                && tag(t)
                && position == Kind::EnumItem =>
        {
            Ok(())
        }
        [c] if word(c) == "C" => match position {
            Kind::StructItem | Kind::UnionItem => Ok(()),
            Kind::EnumItem => Err((
                "an enum with `repr(C)` needs the type of the tag",
                "write the tag type, for example `#[repr(C, u8)]`",
            )),
            _ => Err((
                "`repr(C)` is for a struct or union",
                "remove this attribute",
            )),
        },
        [t] if word(t) == "transparent" && position == Kind::StructItem => Ok(()),
        [c, comma, rest @ ..]
            if word(c) == "C"
                && comma.kind == Kind::Comma
                && align_argument(text, rest)
                && position == Kind::StructItem =>
        {
            Ok(())
        }
        _ if align_argument(text, args) && position == Kind::StructItem => Ok(()),
        [t] if tag(t) && position == Kind::StructItem => {
            Err(("a `repr` with the type of a tag is for an enum", forms))
        }
        [.., t] if matches!(word(t), "i128" | "u128") && position == Kind::EnumItem => Err((
            "a tag has at most 64 bits",
            "use a smaller integer type, such as `u8` or `u64`",
        )),
        _ => Err(("invalid `repr` for this declaration", forms)),
    }
}

/// Whether the remaining arguments are `align(..)` (`layout.repr.align`).
fn align_argument(text: &str, payload: &[Tok]) -> bool {
    let [word, inner, .., close] = payload else {
        return false;
    };
    // the first `(` inside is closed by the `)` before the last one
    let mut depth = 0;
    let closed_early = payload[1..payload.len() - 1].iter().any(|t| {
        match t.kind {
            Kind::LParen => depth += 1,
            Kind::RParen => depth -= 1,
            _ => {}
        }
        depth == 0
    });
    &text[word.start as usize..word.end as usize] == "align"
        && inner.kind == Kind::LParen
        && close.kind == Kind::RParen
        && !closed_early
}

/// Whether the payload of `#[test..]` is empty, `(ignore)` or
/// `(ignore = "reason")` (`test.selection`).
fn test_arguments(text: &str, payload: &[Tok]) -> bool {
    let word =
        |t: &Tok| t.kind == Kind::Ident && &text[t.start as usize..t.end as usize] == "ignore";
    match payload {
        [] => true,
        [
            Tok {
                kind: Kind::LParen, ..
            },
            w,
            Tok {
                kind: Kind::RParen, ..
            },
        ] => word(w),
        [
            Tok {
                kind: Kind::LParen, ..
            },
            w,
            Tok { kind: Kind::Eq, .. },
            Tok {
                kind: Kind::Str, ..
            },
            Tok {
                kind: Kind::RParen, ..
            },
        ] => word(w),
        _ => false,
    }
}
