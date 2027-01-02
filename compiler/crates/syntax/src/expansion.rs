//! Token quotation for built-in macros. Input subtrees and interpolated
//! identifiers keep their token boundaries. Only literal template fragments
//! pass through the lexer. The parser consumes the resulting tokens directly.
//!
//! Every token keeps the source it came from, so that an error in generated
//! code is shown in the program: a copied token at the token it copies, and
//! a new one at the syntax that it was made for.
use crate::{
    Kind, Node, SourceText, Span, Tree,
    diag::{Invented, Run, SourceMap},
    lex,
    parser::P,
    tree::Elem,
};
use std::ops::Range;

/// The text that a node is copied from, and which file it is.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    pub text: &'a SourceText,
    pub file: u32,
}

impl std::ops::Deref for Input<'_> {
    type Target = SourceText;
    fn deref(&self) -> &SourceText {
        self.text
    }
}

impl std::ops::Index<std::ops::Range<usize>> for Input<'_> {
    type Output = str;
    fn index(&self, range: std::ops::Range<usize>) -> &str {
        &self.text[range]
    }
}

/// A stream owns one slab of token spellings. Offsets refer to that slab,
/// just like the lexer's tokens. Splicing copies ranges, never individual
/// heap-allocated names, and cannot change token kinds or fuse neighbours.
#[derive(Default)]
pub struct Tokens {
    spellings: String,
    tokens: Vec<lex::Tok>,
    /// Where the tokens come from, in order, each with its file. A token
    /// without one stands for whatever the stream is spliced in for.
    runs: Vec<(u32, Run)>,
    names: Vec<(u32, Invented)>,
}

impl Tokens {
    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// Whether one of the tokens is the identifier `name`, and not that of a
    /// field or a method.
    pub fn mentions(&self, name: &str) -> bool {
        (self.tokens.iter().enumerate()).any(|(i, t)| {
            t.kind == Kind::Ident
                && self.spellings[t.start as usize..t.end as usize] == *name
                && (i == 0 || self.tokens[i - 1].kind != Kind::Dot)
        })
    }

    /// The length of the text the tokens are spelled in, separators
    /// included: where the next splice starts.
    pub fn text_len(&self) -> u32 {
        self.spellings.len() as u32
    }

    fn push(&mut self, kind: Kind, spelling: &str, joint: bool) {
        if !joint {
            self.spellings.push(' ');
        }
        let start = self.spellings.len() as u32;
        self.spellings.push_str(spelling);
        self.tokens.push(lex::Tok {
            kind,
            start,
            end: self.spellings.len() as u32,
        });
    }

    /// Fixed syntax in a macro definition, never an interpolated program.
    pub fn literal(fragment: &'static str) -> Self {
        let lexed = lex::lex(fragment);
        assert!(lexed.diags.is_empty() && lexed.comments.is_empty());
        let mut result = Self::default();
        let mut last = None;
        for t in lexed.toks {
            if t.kind == Kind::Eof {
                break;
            }
            result.push(
                t.kind,
                &fragment[t.start as usize..t.end as usize],
                last == Some(t.start),
            );
            last = Some(t.end);
        }
        result
    }

    /// Quote a template into one allocation per nonempty buffer, even
    /// when many substitutions separate short literal fragments.
    #[doc(hidden)]
    pub fn concatenate(parts: &[&Self]) -> Self {
        let mut result = Self {
            spellings: String::with_capacity(parts.iter().map(|p| p.spellings.len()).sum()),
            tokens: Vec::with_capacity(parts.iter().map(|p| p.tokens.len()).sum()),
            runs: Vec::with_capacity(parts.iter().map(|p| p.runs.len()).sum()),
            names: Vec::with_capacity(parts.iter().map(|p| p.names.len()).sum()),
        };
        for part in parts {
            result.splice(part);
        }
        result
    }

    pub fn splice(&mut self, other: &Self) {
        let base = self.spellings.len() as u32;
        self.spellings.push_str(&other.spellings);
        self.tokens.extend(other.tokens.iter().map(|t| lex::Tok {
            kind: t.kind,
            start: t.start + base,
            end: t.end + base,
        }));
        if !other.runs.is_empty() {
            let runs = other.runs.iter();
            self.runs
                .extend(runs.map(|&(file, run)| (file, run.moved(base))));
        }
        if !other.names.is_empty() {
            let names = other.names.iter();
            self.names
                .extend(names.map(|&(file, name)| (file, name.moved(base))));
        }
    }

    /// Splice tokens in for the source at `from`. Those that do not come
    /// from a place of their own stand for all of it.
    fn splice_for(&mut self, other: &Self, file: u32, from: Span) {
        let (base, first) = (self.text_len(), self.runs.len());
        self.splice(other);
        self.fill(base, first, file, from);
    }

    /// Let what stands after `base`, where the runs from `first` on lie,
    /// stand for the source at `from` wherever it has no run.
    fn fill(&mut self, base: u32, first: usize, file: u32, from: Span) {
        let own = self.runs.split_off(first);
        let end = Run::copy(self.text_len(), Span::at(0));
        let mut done = base;
        for (source, run) in own.into_iter().chain([(file, end)]) {
            // One byte between two places only separates their tokens.
            if run.at.start > done + 1 {
                let at = Span::new(done, run.at.start);
                let copied = false;
                self.runs.push((file, Run { at, from, copied }));
            }
            done = run.at.end;
            if !run.at.is_empty() {
                self.runs.push((source, run));
            }
        }
    }

    /// The same tokens, made for the syntax `node`.
    pub fn made_for(mut self, node: Node<'_>, input: &Input<'_>) -> Self {
        self.fill(0, 0, input.file, node.span());
        self
    }

    /// The runs and names of tokens that become part of `file`. What was
    /// copied from another file cannot be shown in this one.
    fn within(mut self, file: u32, from: Span) -> Self {
        self.runs.retain(|&(source, _)| source == file);
        for (source, name) in &mut self.names {
            if *source != file {
                (*source, name.from) = (file, from);
            }
        }
        self.fill(0, 0, file, from);
        self
    }

    pub fn ident(name: impl AsRef<str>) -> Self {
        let name = name.as_ref();
        assert!(
            Invented::spelled(name)
                || name.chars().next().is_some_and(lex::is_ident_start)
                    && name.chars().all(lex::is_ident_part)
                    && name != "_"
                    && Kind::keyword(name).is_none()
        );
        let mut result = Self::default();
        result.push(Kind::Ident, name, false);
        result
    }

    /// A name that no program writes, made up for the syntax `node`. A
    /// message that mentions it quotes that syntax instead.
    pub fn invented(name: impl AsRef<str>, node: Node<'_>, input: &Input<'_>) -> Self {
        let name = name.as_ref();
        assert!(Invented::spelled(name));
        let mut result = Self::default();
        result.push(Kind::Ident, name, false);
        let at = Span::new(result.text_len() - name.len() as u32, result.text_len());
        let from = node.span();
        result.names.push((input.file, Invented { at, from }));
        result
    }

    /// A new binding or field with the name that the token `node` spells.
    pub fn named(node: Node<'_>, input: &Input<'_>) -> Self {
        Self::ident(node.text(input)).made_for(node, input)
    }

    pub fn index(index: usize) -> Self {
        Self::integer(index as u128)
    }

    pub fn integer(index: u128) -> Self {
        let mut result = Self::default();
        result.push(Kind::Int, &index.to_string(), false);
        result
    }

    /// Copy tokens, preserving adjacency within the subtree. Trivia, such
    /// as a line comment preceding a generic default, cannot eat a splice.
    pub fn capture(node: Node<'_>, input: &Input<'_>) -> Self {
        Self::capture_with(node, input, |_| None)
    }

    /// Replace selected tokens by declaration identity, retaining adjacency
    /// for the untouched tokens (including operators and numeric suffixes).
    pub fn capture_with(
        node: Node<'_>,
        input: &Input<'_>,
        replace: impl Fn(u32) -> Option<Self>,
    ) -> Self {
        fn visit(
            stream: &mut Tokens,
            node: Node<'_>,
            input: &Input<'_>,
            end: &mut Option<u32>,
            replace: &impl Fn(u32) -> Option<Tokens>,
        ) {
            if let Some(tokens) = replace(node.index()) {
                stream.splice_for(&tokens, input.file, node.span());
                *end = Some(node.span().end);
                return;
            }
            if node.is_token() {
                stream.copy(node, input, *end == Some(node.span().start));
                *end = Some(node.span().end);
            } else {
                for child in node.children() {
                    visit(stream, child, input, end, replace);
                }
            }
        }
        let mut result = Self::default();
        visit(&mut result, node, input, &mut None, &replace);
        result
    }

    fn copy(&mut self, token: Node<'_>, input: &Input<'_>, joint: bool) {
        self.push(token.kind(), token.text(input), joint);
        let from = token.span();
        let end = self.text_len();
        let at = Span::new(end - (from.end - from.start), end);
        // Tokens that stand as they did in the source share one run.
        if let Some((file, last)) = self.runs.last_mut()
            && *file == input.file
            && last.copied
            && from.start.checked_sub(last.from.end) == Some(at.start - last.at.end)
            && (joint || &input.text[last.from.end as usize..from.start as usize] == " ")
        {
            (last.at.end, last.from.end) = (at.end, from.end);
            return;
        }
        let copied = true;
        self.runs.push((input.file, Run { at, from, copied }));
    }

    /// On failure neither the original tree nor its storage is modified.
    pub fn append_items(
        self,
        tree: &mut Tree,
        storage: &mut String,
    ) -> Result<(), Vec<crate::Diagnostic>> {
        self.append_in_mode(tree, storage, false)
    }

    /// Parse generated items in the same import grammar as the enclosing file.
    pub fn append_in_mode(
        self,
        tree: &mut Tree,
        storage: &mut String,
        modules: bool,
    ) -> Result<(), Vec<crate::Diagnostic>> {
        if self.is_empty() {
            return Ok(());
        }
        let Self {
            spellings: mut backing,
            mut tokens,
            ..
        } = self;
        // Each splice begins with one separator. Start the expansion on
        // a fresh line without shifting any of the recorded token spans.
        backing.replace_range(..1, "\n");
        let end = backing.len() as u32;
        tokens.push(lex::Tok {
            kind: Kind::Eof,
            start: end,
            end,
        });
        let mut parser = P::new(&backing, &tokens, vec![]);
        parser.explicit_modules = modules;
        parser.direct_captures = modules;
        parser.file();
        let (suffix, errors) = parser.finish();
        if !errors.is_empty() {
            return Err(errors);
        }
        tree.append_items(&suffix, storage.len() as u32);
        storage.push_str(&backing);
        Ok(())
    }
}

/// Quote fixed syntax and splice token streams in brackets. Literal
/// fragments are tokenized once per template site.
#[macro_export]
macro_rules! quote {
    (@part $fragment:literal) => {{
        static PART: std::sync::OnceLock<$crate::expansion::Tokens> = std::sync::OnceLock::new();
        PART.get_or_init(|| $crate::expansion::Tokens::literal($fragment))
    }};
    (@part [$value:expr]) => {
        &$value
    };
    ($($part:tt)+) => {{
        $crate::expansion::Tokens::concatenate(&[$($crate::quote!(@part $part)),+])
    }};
}

/// Replace disjoint expressions or function items without reparsing the selected module.
/// Selection has already normalized attributes and removed inactive items.
/// Remap both text and tree offsets, including pre-selection ordinals. The
/// new text of the file keeps the old one to show diagnostics in.
pub fn expand_expressions(
    parsed: &mut crate::Parsed,
    text: &mut SourceText,
    file: u32,
    mut edits: Vec<(u32, Tokens, Tokens)>,
    remap: impl FnOnce(&[u32], &dyn Fn(u32) -> u32),
) -> bool {
    if edits.is_empty() || !parsed.diags.is_empty() {
        return false;
    }
    edits.sort_by_key(|e| e.0);
    let mut source = String::new();
    let mut suffix = Tokens::default();
    let mut runs = Vec::new();
    let mut names = Vec::new();
    let original = parsed.tree.flat();
    let mut elems = Vec::new();
    let mut shifts = vec![(0, 0i64)];
    let mut indices = vec![0; parsed.tree.len() + 1];
    let mut retained = Vec::new();
    let mut prev = 0;
    let mut edits = edits.into_iter().peekable();
    let mut i = 0;
    while i < parsed.tree.len() {
        indices[i] = elems.len() as u32;
        let node = parsed.tree.node(i as u32);
        let Some((_, mut replacement, decl)) = edits.next_if(|e| e.0 == i as u32) else {
            retained.push(i);
            elems.push(original[i]);
            i += 1;
            continue;
        };
        let span = node.span();
        if span.start < prev
            || !matches!(
                node.kind(),
                Kind::ClosureExpr | Kind::MethodCall | Kind::CallExpr | Kind::FnItem | Kind::Block
            )
        {
            return false;
        }
        runs.push(Run::copy(source.len() as u32, Span::new(prev, span.start)));
        source.push_str(&text[prev as usize..span.start as usize]);
        let end = replacement.text_len();
        replacement.tokens.push(lex::Tok {
            kind: Kind::Eof,
            start: end,
            end,
        });
        let mut parser = P::new(&replacement.spellings, &replacement.tokens, vec![]);
        parser.explicit_modules = true;
        parser.direct_captures = true;
        if node.kind() == Kind::FnItem {
            parser.item(false);
            // A scoped variant may be paired with the original method
            // in the same trait or implementation.
            if parser.at(Kind::Fn) {
                parser.item(false);
            }
        } else if node.kind() == Kind::Block {
            parser.block();
        } else {
            parser.expr();
            // A closure passes the places that it borrows as arguments of
            // their own, after it.
            while node.kind() == Kind::ClosureExpr && parser.eat(Kind::Comma) {
                parser.expr();
            }
        }
        if !parser.at(Kind::Eof) {
            return false;
        }
        let (expr, errors) = parser.finish();
        if !errors.is_empty() {
            return false;
        }
        let base = elems.len() as u32;
        let at = source.len() as u32;
        for mut elem in expr.flat().iter().copied() {
            elem.next += base;
            elem.start += at;
            elem.end += at;
            elems.push(elem);
        }
        let replacement = replacement.within(file, span);
        runs.extend(replacement.runs.iter().map(|(_, run)| run.moved(at)));
        names.extend(replacement.names.iter().map(|(_, name)| name.moved(at)));
        source.push_str(&replacement.spellings);
        prev = span.end;
        shifts.push((prev, source.len() as i64 - i64::from(prev)));
        suffix.splice(&decl.within(file, span));
        i = node.end_index() as usize;
    }
    if edits.next().is_some() {
        return false;
    }
    indices[i] = elems.len() as u32;
    let translate = |at: u32| {
        let k = shifts.partition_point(|s| s.0 <= at);
        (i64::from(at) + shifts[k - 1].1) as u32
    };
    for i in retained {
        let old = original[i];
        let elem = &mut elems[indices[i] as usize];
        elem.start = translate(old.start);
        elem.end = translate(old.end);
        elem.next = indices[old.next as usize];
    }
    let end = text.len() as u32;
    runs.push(Run::copy(source.len() as u32, Span::new(prev, end)));
    source.push_str(&text[prev as usize..end as usize]);
    let at = source.len() as u32;
    runs.extend(suffix.runs.iter().map(|(_, run)| run.moved(at)));
    names.extend(suffix.names.iter().map(|(_, name)| name.moved(at)));
    let mut tree = Tree::new(elems);
    if suffix.append_in_mode(&mut tree, &mut source, true).is_err() {
        return false;
    }
    if let Some(ordinals) = &mut parsed.ordinals {
        for (at, _) in std::sync::Arc::make_mut(ordinals) {
            *at = translate(*at);
        }
    }
    remap(&indices, &translate);
    parsed.tree = tree;
    parsed.comments.clear();
    *text = text.rewritten(source, SourceMap::new(runs, names));
    true
}

/// A file put together from whole declarations of other revisions of it.
/// Nothing is parsed again: a generated declaration can hold tokens that no
/// source spells.
pub struct Assembly {
    elems: Vec<Elem>,
    text: String,
    map: SourceMap,
    /// The file and the nodes inside it that are still being filled.
    open: Vec<usize>,
}

impl Assembly {
    /// Begin a file like the one that `root` is.
    pub fn new(root: Node<'_>) -> Self {
        let mut result = Self {
            elems: Vec::with_capacity(root.subtree().size_hint().0),
            text: String::with_capacity(root.span().end as usize),
            map: SourceMap::default(),
            open: Vec::new(),
        };
        result.open(root);
        result
    }

    /// The index and the position of what is added next.
    pub fn end(&self) -> (u32, u32) {
        (self.elems.len() as u32, self.text.len() as u32)
    }

    /// Add part of the source with the nodes in it, which have the same
    /// parent.
    pub fn copy<'a>(
        &mut self,
        source: &SourceText,
        bytes: Range<u32>,
        nodes: impl IntoIterator<Item = Node<'a>>,
    ) {
        let at = self.text.len() as u32;
        self.map
            .push(Run::copy(at, Span::new(bytes.start, bytes.end)));
        self.add(source, bytes, nodes);
    }

    /// Add part of a rewritten text of the source, where `place` tells how
    /// what the part leads to has moved. None if some of it is gone.
    pub fn keep<'a>(
        &mut self,
        rewritten: &SourceText,
        bytes: Range<u32>,
        nodes: impl IntoIterator<Item = Node<'a>>,
        place: impl Fn(Span) -> Option<Span>,
    ) -> Option<()> {
        let (at, part) = (self.text.len() as u32, Span::new(bytes.start, bytes.end));
        self.map.extend(rewritten.map()?, part, at, place)?;
        self.add(rewritten, bytes, nodes);
        Some(())
    }

    fn add<'a>(
        &mut self,
        text: &SourceText,
        bytes: Range<u32>,
        nodes: impl IntoIterator<Item = Node<'a>>,
    ) {
        let by = self.text.len() as i64 - i64::from(bytes.start);
        for node in nodes {
            debug_assert!(bytes.start <= node.span().start && node.span().end <= bytes.end);
            node.append_moved(&mut self.elems, by);
        }
        text.visit(bytes.start as usize..bytes.end as usize, |part| {
            self.text.push_str(part);
        });
    }

    /// Add text that belongs to no node, and to no source.
    pub fn space(&mut self, text: &str) {
        self.text.push_str(text);
    }

    /// Place a computed name as one identifier. No adjacent token may
    /// join it, even if its spelling is supplied by another file.
    pub fn identifier(&mut self, name: &str) -> bool {
        if !crate::macros::identifier(name) {
            return false;
        }
        self.token(Kind::Ident, name);
        true
    }

    /// Place the nominal type of the current implementation.
    pub fn self_type(&mut self) {
        self.open_kind(Kind::PathType);
        self.open_kind(Kind::PathSeg);
        self.token(Kind::SelfUpper, "Self");
        self.close();
        self.close();
    }

    /// Place a reference to a type introduced by this expansion.
    /// The caller supplies the validated declaration name. It consists
    /// of one segment even when fragments come from different files.
    pub fn local_type(&mut self, name: &str) -> bool {
        if !crate::macros::identifier(name) {
            return false;
        }
        self.open_kind(Kind::PathType);
        self.open_kind(Kind::PathSeg);
        self.token(Kind::Ident, name);
        self.close();
        self.close();
        true
    }

    /// A single value path in a generated call. The resolver supplies
    /// the binding for the callee and binds forwarded arguments locally.
    pub fn value_path(&mut self, name: &str, types: &[&str]) -> bool {
        if !crate::macros::identifier(name) || types.iter().any(|ty| !crate::macros::identifier(ty))
        {
            return false;
        }
        self.place_value(name, types);
        true
    }

    fn place_value(&mut self, name: &str, types: &[&str]) {
        self.open_kind(Kind::PathExpr);
        self.open_kind(Kind::PathSeg);
        self.token(Kind::Ident, name);
        if !types.is_empty() {
            self.open_kind(Kind::GenericArgs);
            self.token(Kind::Lt, "<");
            for (index, ty) in types.iter().enumerate() {
                if index != 0 {
                    self.comma();
                    self.space(" ");
                }
                self.local_type(ty);
            }
            self.token(Kind::Gt, ">");
            self.close();
        }
        self.close();
        self.close();
    }

    /// A declared passing mode is part of the argument, even though
    /// a borrow is written after the colon in the signature.
    pub fn forward_argument(&mut self, source: &str, param: Node<'_>) -> bool {
        let Some(id) = param.child(Kind::Ident) else {
            return false;
        };
        let name = id.text(source);
        let Some(ty) = param.child(Kind::RefType) else {
            return self.value_path(name, &[]);
        };
        if !crate::macros::identifier(name) {
            return false;
        }
        self.open_kind(Kind::RefExpr);
        self.token(Kind::Amp, "&");
        if ty.child(Kind::Mut).is_some() {
            self.token(Kind::Mut, "mut");
            self.space(" ");
        }
        self.place_value(name, &[]);
        self.close();
        true
    }

    /// Keep the type of a computed length even in an untyped position.
    pub fn length_literal(&mut self, length: u64) {
        self.open_kind(Kind::Lit);
        self.token(Kind::Int, &format!("{length}usize"));
        self.close();
    }

    /// An identifier's text cannot contain a quote or an escape.
    pub fn name_literal(&mut self, name: &str) -> bool {
        if !crate::macros::identifier(name) {
            return false;
        }
        self.open_kind(Kind::Lit);
        self.token(Kind::Str, &format!("\"{name}\""));
        self.close();
        true
    }

    /// Separate two entries from independently quoted lists.
    pub fn comma(&mut self) {
        self.token(Kind::Comma, ",");
    }

    fn token(&mut self, kind: Kind, spelling: &str) {
        let (index, start) = self.end();
        self.text.push_str(spelling);
        self.elems.push(Elem {
            kind,
            start,
            end: self.text.len() as u32,
            next: index + 1,
        });
    }

    /// Begin a node like this one. What is added next goes inside it.
    pub fn open(&mut self, node: Node<'_>) {
        self.open_kind(node.kind());
    }

    fn open_kind(&mut self, kind: Kind) {
        self.open.push(self.elems.len());
        self.elems.push(Elem {
            kind,
            start: 0,
            end: 0,
            next: 0,
        });
    }

    /// End the node that was begun last. As after a parse, it spans what was
    /// added inside it, and not the space around that.
    pub fn close(&mut self) {
        let at = self.open.pop().expect("a node is open");
        let inside = match &self.elems[at + 1..] {
            [] => self.text.len() as u32..self.text.len() as u32,
            [first, rest @ ..] => first.start..rest.last().unwrap_or(first).end,
        };
        let next = self.elems.len() as u32;
        let node = &mut self.elems[at];
        (node.start, node.end, node.next) = (inside.start, inside.end, next);
    }

    /// The file, with the map that leads to the source.
    pub fn finish(mut self) -> (Tree, String, SourceMap) {
        self.close();
        assert!(self.open.is_empty(), "every node inside the file is closed");
        (Tree::new(self.elems), self.text, self.map)
    }
}

/// The closure type that the interface `name<args>` of `closure_parameter`
/// stands for.
pub fn closure_type(name: &str, args: &[String]) -> Option<String> {
    let modes = name.strip_prefix("Invoke")?;
    let projected = modes.strip_suffix("Output");
    let mut args = args.iter();
    let inputs = projected.unwrap_or(modes).chars().map(|mode| {
        let arg = args.next()?;
        Some(match mode {
            'V' => arg.clone(),
            'S' => format!("&{arg}"),
            'M' => format!("&mut {arg}"),
            _ => return None,
        })
    });
    let inputs = inputs.collect::<Option<Vec<_>>>()?.join(", ");
    Some(match args.next().map(String::as_str) {
        Some("()") => format!("|{inputs}|"),
        Some(result) => format!("|{inputs}| -> {result}"),
        None => format!("|{inputs}| -> _"),
    })
}

/// Whether a type parameter is the anonymous one that `closure_parameter`
/// declares. Two more parameters follow one of such a type: the places that
/// the closure borrows by `&`, and those that it borrows by `&mut`.
pub fn is_closure_generic(name: &str) -> bool {
    name.starts_with("$Closure")
}

/// Lower a closure parameter to a callable interface shared by declarations,
/// overrides and forwarding functions. The anonymous binder is a token that
/// cannot be spelled by source programs. Its origin survives token splicing.
///
/// `f: |A| -> R` becomes `f: F, shared: &F::Shared, excl: &mut F::Excl`, and
/// whoever calls `f` or passes it on passes these places with it. Nothing
/// then stores a loan, and no function is copied for the closures it takes.
///
/// `own` names an interface to declare next to the function, for a closure
/// type that takes more inputs than those of the library do.
pub fn closure_parameter(
    tree: &Tree,
    item: Node<'_>,
    text: &Input<'_>,
    own: Option<&str>,
    refers: impl Fn(Node<'_>, Node<'_>) -> bool,
) -> Option<(u32, Tokens, Tokens)> {
    use Kind as K;
    let params = item.child(K::Params)?;
    let (pos, param) = params
        .children()
        .filter(|p| p.kind() == K::Param)
        .enumerate()
        .find(|(_, p)| p.child(K::ClosureType).is_some())?;
    let ty = param.child(K::ClosureType)?;
    let binding = param.child(K::Ident)?;
    let name = Tokens::capture(binding, text);
    let mut iface = String::from("Invoke");
    let mut args = Tokens::default();
    for input in ty.children().filter(|p| p.kind() == K::Param) {
        let mut t = input.children().find(|n| !n.is_token())?;
        if t.kind() == K::RefType {
            iface.push(if t.child(K::Mut).is_some() { 'M' } else { 'S' });
            t = t.children().find(|n| !n.is_token())?;
        } else {
            iface.push('V');
        }
        let arg = Tokens::capture(t, text);
        args.splice(&crate::quote!([arg] ","));
    }
    // A fresh output, absent from all inputs, is determined by the
    // callback implementation. Project it so the solver can use its
    // bounds even in calls with no expected result type.
    let gs = item.child(K::Generics);
    let output = ty.child(K::Arrow).and_then(|_| ty.children().last());
    let projected = gs.and_then(|g| {
        g.children().find(|p| {
            let Some(id) = p.child(K::Ident) else {
                return false;
            };
            p.kind() == K::GenericParam
                && p.span() == id.span()
                && matches!(
                    iface.as_str(),
                    "InvokeV" | "InvokeVV" | "InvokeS" | "InvokeSS"
                )
                && output.is_some_and(|o| o.text(text) == id.text(text))
                && (params.index()..params.end_index())
                    .map(|i| tree.node(i))
                    .filter(|n| n.kind() == K::Ident && n.text(text) == id.text(text))
                    .count()
                    == 1
        })
    });
    let result = if projected.is_some() {
        iface.push_str("Output");
        Tokens::default()
    } else if ty.child(K::Arrow).is_some() {
        Tokens::capture(ty.children().last()?, text)
    } else {
        Tokens::literal("()")
    };
    let inputs = ty.children().filter(|p| p.kind() == K::Param).count();
    let own = own.filter(|_| inputs > 2);
    let mut declared = Tokens::default();
    let interface = if let Some(own) = own {
        let name = Tokens::invented(own, ty, text);
        let mut types = Tokens::default();
        let mut takes = Tokens::default();
        for (i, mode) in iface["Invoke".len()..].chars().enumerate() {
            let t = Tokens::ident(format!("A{i}"));
            let x = Tokens::ident(format!("x{i}"));
            let mode = match mode {
                'M' => crate::quote!("&mut"),
                'S' => crate::quote!("&"),
                _ => Tokens::default(),
            };
            types.splice(&crate::quote!([t] ","));
            takes.splice(&crate::quote!("," [x] ":" [mode] [t]));
        }
        let vis = item.child(K::Vis);
        let vis = vis.map(|v| Tokens::capture(v, text)).unwrap_or_default();
        declared = crate::quote!([vis] "trait" [name] "<" [types] "R> { type Shared: ?Discard; type Excl: ?Discard; fn invoke(&mut self, shared: &Self::Shared, excl: &mut Self::Excl" [takes] ") -> R; }")
            .made_for(param, text);
        name
    } else {
        let name = Tokens::ident(iface);
        crate::quote!("::std::ops::"[name])
    };
    let shared = Tokens::invented(format!("$Shared{pos}"), ty, text);
    let excl = Tokens::invented(format!("$Excl{pos}"), ty, text);
    let places = crate::quote!([shared] "," [excl]);
    let generic = format!("$Closure{pos}");
    let generic = Tokens::invented(generic, ty, text);
    // The parameter takes any closure, one that has to stay on its thread
    // as well (`types.class.send`).
    let bound =
        crate::quote!([generic] ": ?::std::marker::Send +" [interface] "<" [args] [result] ">");
    let bound = bound.made_for(ty, text);
    let function = item.child(K::Ident)?;
    let mut declarations = Tokens::default();
    // The anonymous parameter stands last, so that the arguments written at
    // a call are those of the parameters written here.
    for g in gs
        .into_iter()
        .flat_map(|g| g.children())
        .filter(|g| !g.is_token())
    {
        if projected.is_some_and(|p| p.index() == g.index()) {
            continue;
        }
        let g = Tokens::capture(g, text);
        declarations.splice(&crate::quote!([g] ","));
    }
    // Where the closure is passed on or captured, and the lists of the
    // calls of it.
    let mut passed = Vec::new();
    let mut opens = Vec::new();
    let mut bindings = vec![binding];
    let mut mutable = Vec::new();
    let calls: Vec<_> = item
        .child(K::Block)
        .into_iter()
        .flat_map(|b| b.index()..b.end_index())
        .filter_map(|i| {
            let call = tree.node(i);
            if call.kind() == K::LetStmt
                && let Some(value) = call.child(K::PathExpr)
                && bindings.iter().any(|&b| refers(value, b))
                && let Some(pattern) = call.child(K::IdentPat)
                && let Some(alias) = pattern.child(K::Ident)
            {
                bindings.push(alias);
                if pattern.span() == alias.span() {
                    mutable.push(alias.index());
                }
            }
            let names =
                |n: Node<'_>| n.kind() == K::PathExpr && bindings.iter().any(|&b| refers(n, b));
            if matches!(call.kind(), K::CallExpr | K::MethodCall) {
                let args = call.child(K::Args)?;
                passed.extend(args.children().filter(|&n| names(n)).map(|n| n.index()));
            }
            if call.kind() == K::Capture
                && let Some(name) = call.captured_name()
                && bindings.iter().any(|&b| refers(name, b))
            {
                passed.push(call.index());
            }
            if call.kind() != K::CallExpr {
                return None;
            }
            let base = call.children().next()?;
            names(base).then(|| {
                opens.extend(
                    call.child(K::Args)
                        .and_then(|a| Some(a.children().next()?.index())),
                );
                base.index()
            })
        })
        .collect();
    let def = Tokens::capture_with(item, text, |i| {
        if mutable.contains(&i) {
            let alias = Tokens::capture(tree.node(i), text);
            return Some(crate::quote!("mut"[alias]));
        }
        if i == function.index() {
            let f = Tokens::capture(function, text);
            return Some(crate::quote!([f] "<" [declarations] [bound] ">"));
        }
        if gs.is_some_and(|g| g.index() == i) {
            return Some(Tokens::default());
        }
        if i == param.index() {
            return Some(
                crate::quote!("mut" [name] ":" [generic] "," [shared] ": &" [generic] "::Shared," [excl] ": &mut" [generic] "::Excl"),
            );
        }
        if projected.is_some_and(|p| {
            tree.node(i).kind() == K::Ident
                && p.child(K::Ident).is_some_and(|id| refers(tree.node(i), id))
        }) {
            return Some(crate::quote!([generic] "::Output"));
        }
        if passed.contains(&i) {
            let closure = Tokens::capture(tree.node(i), text);
            return Some(crate::quote!([closure] "," [places]));
        }
        if opens.contains(&i) {
            return Some(crate::quote!("(" [places] ","));
        }
        if calls.contains(&i) {
            let callee = Tokens::capture(tree.node(i), text);
            return Some(crate::quote!([callee] ".invoke"));
        }
        None
    });
    Some((item.index(), def, declared))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splices_preserve_tokens_and_reject_incomplete_items_atomically() {
        let mut text = "struct S<T // comment\n : Copy> {}".to_owned();
        let mut tree = crate::parse(&text).tree;
        let original = tree.len();
        let decl = tree.root().child(Kind::StructItem).unwrap();
        let source = SourceText::from(text.as_str());
        let input = Input {
            text: &source,
            file: 0,
        };
        let generics = decl.child(Kind::Generics).unwrap();
        let name = Tokens::ident("Alias");
        let expansion = crate::quote!("struct" [name] [Tokens::capture(generics, &input)] "{}");
        expansion.append_items(&mut tree, &mut text).unwrap();
        assert_eq!(tree.node(original as u32).kind(), Kind::StructItem);
        assert_eq!(
            tree.node(original as u32)
                .child(Kind::Ident)
                .unwrap()
                .text(&text),
            "Alias"
        );
        let before = (tree.len(), text.clone());
        assert!(
            Tokens::literal("impl {")
                .append_items(&mut tree, &mut text)
                .is_err()
        );
        assert_eq!((tree.len(), text), before);
    }

    /// What a diagnostic at `part` of the rewritten text shows.
    fn shown<'a>(text: &'a SourceText, part: &str) -> &'a str {
        let at = text.find(part).expect(part) as u32;
        let at = Span::new(at, at + part.len() as u32);
        let at = text.map().unwrap().shown(at);
        &text.physical().unwrap()[at.start as usize..at.end as usize]
    }

    /// `|x| body` becomes `Made { }` and `fn call(x) { body }`.
    fn lower(written: &str, file: u32) -> SourceText {
        let mut text = SourceText::from(written);
        let mut parsed = crate::parse_direct_captures(written);
        assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
        loop {
            let tree = parsed.tree.clone();
            let Some(closure) = tree.all().find(|n| n.kind() == Kind::ClosureExpr) else {
                return text;
            };
            let input = &Input { text: &text, file };
            let made = Tokens::invented(format!("Proverb{}", closure.index()), closure, input);
            let param = closure
                .child(Kind::Params)
                .unwrap()
                .children()
                .nth(1)
                .unwrap();
            let param = Tokens::capture(param, input);
            let body = Tokens::capture(closure.children().last().unwrap(), input);
            let value = quote!([made] "{}");
            let decl = quote!("fn" [made] "(" [param] ": u32) { let y = " [body] "; }");
            let edits = vec![(closure.index(), value, decl)];
            assert!(expand_expressions(
                &mut parsed,
                &mut text,
                file,
                edits,
                |_, _| {}
            ));
        }
    }

    #[test]
    fn expanded_tokens_keep_their_places() {
        let written = "fn f() {\n    g(|x| h(x,  1), 2); // two\n    k(3)\n}\n";
        let text = lower(written, 0);
        for (part, expected) in [
            ("k(3)", "k(3)"),
            ("2); // two", "2); // two"),
            ("{}", "|x| h(x,  1)"),
            ("fn Proverb", "|x| h(x,  1)"),
            // The spelling of the white space between tokens is not kept.
            ("h(x, 1)", "h(x,  1)"),
            // A span that also holds generated tokens shows all they stand for.
            ("1) ;", "|x| h(x,  1)"),
        ] {
            assert_eq!(shown(&text, part), expected, "{part}");
        }
        let name = &text.as_str()[text.find("Proverb").unwrap()..];
        let name = &name[..name.find(' ').unwrap()];
        assert_eq!(text.invented(name).as_deref(), Some("|x| h(x, 1)"));
    }

    #[test]
    fn a_nested_expansion_leads_to_the_file() {
        let written = "fn f() { g(|x| h(|z| z + x, 1), 2); k(3) }";
        let text = lower(written, 0);
        for (part, expected) in [
            ("z + x", "z + x"),
            ("k(3)", "k(3)"),
            ("1) ; }", "|x| h(|z| z + x, 1)"),
        ] {
            assert_eq!(shown(&text, part), expected, "{part}: {}", *text);
        }
        let closures = ["|z| z + x", "|x| h(|z| z + x, 1)"];
        let words: Vec<_> = Invented::words(&text).collect();
        assert_eq!(words.len(), text.map().unwrap().names().len());
        for name in words {
            let shown = text.invented(name).unwrap();
            assert!(closures.contains(&&*shown), "{name}: {shown}");
        }
    }

    #[test]
    fn what_another_file_holds_is_shown_at_the_place_expanded() {
        let other = SourceText::from("fn long(a: u32, b: u32) {}");
        let tree = crate::parse(&other).tree;
        let item = tree.root().children().next().unwrap();
        let copied = Tokens::capture(
            item,
            &Input {
                text: &other,
                file: 7,
            },
        );
        let written = "fn f() { g(|x| x) }";
        let mut text = SourceText::from(written);
        let mut parsed = crate::parse_direct_captures(written);
        let closure = (parsed.tree.all())
            .find(|n| n.kind() == Kind::ClosureExpr)
            .unwrap();
        let edits = vec![(closure.index(), Tokens::ident("long"), copied)];
        assert!(expand_expressions(
            &mut parsed,
            &mut text,
            3,
            edits,
            |_, _| {}
        ));
        assert_eq!(shown(&text, "b: u32"), "|x| x");
    }
}
