//! The rules for local names, stated without an algorithm: each name a
//! program binds is visible in one or two stretches of the program.
//!
//! The syntax tree is an array in source order, so a stretch is a range of
//! indices. A use of a name at `i` means the binding of that name whose
//! stretch holds `i` and starts last.

use proverb_syntax::{Kind, Node};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Space {
    Type,
    Value,
    /// decided by what its bounds mean, which is not a local question
    Bounds,
    Both,
}

#[derive(Clone, Debug)]
pub struct Binding {
    /// the token that declares the name
    pub decl: u32,
    pub space: Space,
    /// where it is visible: from the first index up to the second
    pub at: Vec<(u32, u32)>,
    /// an entry of a `use` inside a block, which means something outside
    pub import: bool,
}

pub fn is_pattern(kind: Kind) -> bool {
    use Kind::*;
    matches!(
        kind,
        WildPat | IdentPat | LitPat | RefPat | TuplePat | PathPat | TupleStructPat | StructPat
            | RestPat | WitnessPat | BindPat | OrPat | RangePat | SlicePat | ParenPat
    )
}

fn is_item(kind: Kind) -> bool {
    use Kind::*;
    matches!(
        kind,
        FnItem | StructItem | EnumItem | UnionItem | TraitItem | TypeItem | ConstItem | StaticItem
            | PropItem | PermItem
    )
}

fn start(n: Node) -> u32 {
    n.index()
}
fn end(n: Node) -> u32 {
    n.end_index()
}

pub struct Scopes<'a> {
    pub out: Vec<Binding>,
    /// the name of a pattern that is a constant or a variant, and binds nothing
    pub matched: &'a dyn Fn(u32) -> bool,
}

impl Scopes<'_> {
    fn bind(&mut self, name: Node, space: Space, at: &[(u32, u32)]) {
        self.out.push(Binding { decl: name.index(), space, at: at.to_vec(), import: false });
    }

    /// The names a pattern binds.
    fn pattern(&mut self, p: Node, at: &[(u32, u32)]) {
        match p.kind() {
            Kind::IdentPat => {
                if let Some(x) = p.child(Kind::Ident) && !(self.matched)(x.index()) {
                    self.bind(x, Space::Value, at);
                }
            }
            // the names of the first alternative are those of all
            Kind::OrPat => {
                if let Some(first) = p.children().find(|c| is_pattern(c.kind())) {
                    self.pattern(first, at);
                }
            }
            Kind::RangePat => {}
            _ => {
                for c in p.children() {
                    match c.kind() {
                        Kind::AnyNames => {
                            for x in c.children().filter(|c| c.kind() == Kind::Ident) {
                                self.bind(x, Space::Both, at);
                            }
                        }
                        // `S { x }` binds `x`
                        Kind::FieldPat => match c.children().find(|s| is_pattern(s.kind())) {
                            Some(sub) => self.pattern(sub, at),
                            None => {
                                if let Some(x) = c.child(Kind::Ident) {
                                    self.bind(x, Space::Value, at);
                                }
                            }
                        },
                        Kind::Ident if p.kind() == Kind::WitnessPat => self.bind(c, Space::Value, at),
                        k if is_pattern(k) => self.pattern(c, at),
                        _ => {}
                    }
                }
            }
        }
    }

    /// The names of `# (a, b)` and `# {k: a}`.
    fn proofs(&mut self, c: Node, at: &[(u32, u32)]) {
        for x in c.children().filter(|t| t.kind() == Kind::Ident) {
            self.bind(x, Space::Value, at);
        }
        for list in c.children().filter(|l| l.kind() == Kind::NamedPerms) {
            for entry in list.children().filter(|e| e.kind() == Kind::PermEntry) {
                if let Some(x) = entry.children().filter(|t| t.kind() == Kind::Ident).nth(1) {
                    self.bind(x, Space::Value, at);
                }
            }
        }
    }

    fn generics(&mut self, owner: Node, g: Node) {
        for p in g.children() {
            if let Some(x) = p.child(Kind::Ident) {
                let space = match p.kind() {
                    Kind::ConstParam => Space::Value,
                    Kind::GenericParam => Space::Bounds,
                    _ => continue,
                };
                // a bound may mention a later parameter
                let mut at = vec![(start(g), end(owner))];
                // A struct's alignment can read its const parameters before the list.
                if owner.kind() == Kind::StructItem && p.kind() == Kind::ConstParam {
                    for attr in owner.children().filter(|c| c.kind() == Kind::Attr) {
                        if let Some(a) = attr.child(Kind::ReprAlign) {
                            at.push((start(a), end(a)));
                        }
                    }
                }
                self.bind(x, space, &at);
            }
        }
    }

    /// Each parameter is visible after itself, up to `to`, and in `also`.
    fn params(&mut self, ps: Node, to: u32, also: &[(u32, u32)]) {
        for p in ps.children() {
            let mut at = vec![(end(p), to)];
            at.extend(also);
            match p.kind() {
                Kind::SelfParam => {
                    if let Some(x) = p.child(Kind::SelfLower) {
                        self.bind(x, Space::Value, &at);
                    }
                }
                Kind::Param => {
                    if let Some(x) = p.child(Kind::Ident) {
                        self.bind(x, Space::Value, &at);
                    }
                }
                Kind::ClosureParam => {
                    for c in p.children().filter(|c| is_pattern(c.kind())) {
                        self.pattern(c, &at);
                    }
                }
                _ => {}
            }
        }
    }

    fn contract(&mut self, clause: Node, to: u32) {
        for item in clause.children().filter(|c| c.kind() == Kind::ContractItem) {
            let first = item.children().find(|c| c.kind() != Kind::Mut);
            if let Some(x) = first.filter(|c| c.kind() == Kind::Ident)
                && item.child(Kind::Colon).is_some()
            {
                self.bind(x, Space::Value, &[(end(item), to)]);
            }
        }
    }

    /// Every binding of `n` and what is inside it. `within` is the operator
    /// of the chain `n` is an operand of.
    pub fn walk<'t>(&mut self, n: Node, text: &'t str, within: Option<&'t str>) {
        self.node(n, text);
        let op = (n.kind() == Kind::BinExpr).then(|| operator(n, text)).flatten();
        if let Some(op) = op.filter(|_| op != within) {
            self.chain(n, op, end(n), text);
        }
        for c in n.children().filter(|c| !c.is_token()) {
            self.walk(c, text, op);
        }
    }

    fn node(&mut self, n: Node, text: &str) {
        let to = end(n);
        match n.kind() {
            Kind::Block => {
                for c in n.children() {
                    if is_item(c.kind()) {
                        if let Some(x) = c.child(Kind::Ident) {
                            let space = match c.kind() {
                                Kind::FnItem | Kind::ConstItem | Kind::StaticItem | Kind::PropItem => Space::Value,
                                _ => Space::Type,
                            };
                            self.bind(x, space, &[(start(n), to)]);
                        }
                    } else if c.kind() == Kind::UseItem {
                        self.imports(c, start(n), to);
                    } else if c.kind() == Kind::LetStmt {
                        let at = [(end(c), to)];
                        for p in c.children() {
                            match p.kind() {
                                // `h: let p = e else { .. };`
                                Kind::Ident => self.bind(p, Space::Value, &at),
                                Kind::PermBinds => self.proofs(p, &at),
                                k if is_pattern(k) => self.pattern(p, &at),
                                _ => {}
                            }
                        }
                    }
                }
            }
            Kind::IfExpr | Kind::WhileExpr => {
                let Some((cond, then, els)) = n.conditional_parts() else { return };
                let mut linked = false;
                self.links(cond, end(then), &mut linked);
                if let Some(h) = n.child(Kind::Ident) {
                    let mut at = vec![(start(then), end(then))];
                    if let Some(e) = els.filter(|_| !linked) {
                        at.push((start(e), end(e)));
                    }
                    self.bind(h, Space::Value, &at);
                }
            }
            Kind::MatchArm => {
                let arrow = n.child(Kind::FatArrow).map_or(to, start);
                for c in n.children() {
                    if is_pattern(c.kind()) {
                        self.pattern(c, &[(end(c), to)]);
                    } else if c.kind() == Kind::Ident {
                        self.bind(c, Space::Value, &[(arrow, to)]);
                    }
                }
            }
            Kind::MatchesExpr => {
                for c in n.children().filter(|c| is_pattern(c.kind())) {
                    self.pattern(c, &[(end(c), to)]);
                }
            }
            Kind::ForExpr | Kind::UsingExpr => {
                let mut parts = n.children().filter(|c| {
                    !c.is_token()
                        && !is_pattern(c.kind())
                        && !matches!(c.kind(), Kind::UsingKey | Kind::PermBinds | Kind::Gives)
                });
                let _head = parts.next();
                let at = [(parts.next().map_or(to, start), to)];
                for c in n.children() {
                    match c.kind() {
                        Kind::PermBinds => self.proofs(c, &at),
                        Kind::UsingKey => {
                            for p in c.children().filter(|p| is_pattern(p.kind())) {
                                self.pattern(p, &at);
                            }
                        }
                        k if is_pattern(k) => self.pattern(c, &at),
                        _ => {}
                    }
                }
            }
            // `Any<|S: B| -> Body>`: a bound may mention a later hidden type
            Kind::ClosureType if of_any(n, text) => {
                for c in n.children().filter(|c| c.kind() == Kind::Param) {
                    if let Some(x) = c.child(Kind::Ident) {
                        self.bind(x, Space::Bounds, &[(start(n), to)]);
                    }
                }
            }
            Kind::ClosureExpr | Kind::QuantExpr | Kind::ClosureType => {
                for c in n.children() {
                    match c.kind() {
                        Kind::Params => self.params(c, to, &[]),
                        Kind::Param | Kind::ClosureParam => {
                            if let Some(x) = c.child(Kind::Ident) {
                                self.bind(x, Space::Value, &[(end(c), to)]);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Kind::TupleType => self.params(n, to, &[]),
            Kind::StructItem => {
                for c in n.children().filter(|c| c.kind() == Kind::FieldList) {
                    for f in c.children().filter(|f| f.kind() == Kind::Field) {
                        if let Some(x) = f.child(Kind::Ident) {
                            self.bind(x, Space::Value, &[(end(f), to)]);
                        }
                    }
                }
                self.heads(n, &[]);
            }
            Kind::TraitItem | Kind::ImplItem => {
                for c in n.children().filter(|c| c.kind() == Kind::ItemList) {
                    for m in c.children() {
                        let space = match m.kind() {
                            Kind::TypeItem => Space::Type,
                            Kind::ConstItem => Space::Value,
                            _ => continue,
                        };
                        if let Some(x) = m.child(Kind::Ident) {
                            self.bind(x, space, &[(start(c), end(c))]);
                        }
                    }
                }
                self.heads(n, &[]);
            }
            Kind::FnItem => {
                // `#[decreases(e)]` stands before the parameters it is about
                let measures: Vec<_> = n
                    .children()
                    .filter(|a| proverb_syntax::decreases_measure(*a).is_some())
                    .map(|a| (start(a), end(a)))
                    .collect();
                self.heads(n, &measures);
                let gives: Vec<_> = n
                    .children()
                    .filter(|c| c.kind() == Kind::Gives)
                    .map(|c| (start(c), end(c)))
                    .collect();
                for c in n.children() {
                    match c.kind() {
                        // a result is named in the types of later results,
                        // and in what the function gives
                        Kind::Ret => {
                            if let Some(named) = c.child(Kind::NamedRet) {
                                self.params(named, end(named), &gives);
                            }
                        }
                        Kind::Needs => self.contract(c, to),
                        Kind::Gives => self.contract(c, end(c)),
                        _ => {}
                    }
                }
            }
            Kind::PropCtor => self.heads(n, &[]),
            k if is_item(k) => self.heads(n, &[]),
            _ => {}
        }
    }

    fn heads(&mut self, n: Node, also: &[(u32, u32)]) {
        for c in n.children() {
            match c.kind() {
                Kind::Generics => self.generics(n, c),
                Kind::Params => self.params(c, end(n), also),
                _ => {}
            }
        }
    }

    /// `let p = e` in a condition: its names hold after it, up to `to`.
    fn links(&mut self, c: Node, to: u32, linked: &mut bool) {
        match c.kind() {
            Kind::LetExpr => {
                *linked = true;
                let at = [(end(c), to)];
                for p in c.children() {
                    if is_pattern(p.kind()) {
                        self.pattern(p, &at);
                    } else if p.kind() == Kind::PermBinds {
                        self.proofs(p, &at);
                    }
                }
            }
            Kind::BinExpr | Kind::ParenExpr | Kind::NamedCond => {
                for s in c.children().filter(|s| !s.is_token()) {
                    self.links(s, to, linked);
                }
            }
            _ => {}
        }
    }

    /// `(h: c) && d`: `h` holds in the later operands of the chain. A chain
    /// is read without regard to associativity.
    fn chain(&mut self, n: Node, op: &str, to: u32, text: &str) {
        for c in n.children().filter(|c| !c.is_token()) {
            if c.kind() == Kind::BinExpr && operator(c, text) == Some(op) {
                self.chain(c, op, to, text);
            } else if c.kind() == Kind::NamedCond
                && let Some(h) = c.child(Kind::Ident)
            {
                self.bind(h, Space::Value, &[(end(c), to)]);
            }
        }
    }

    fn imports(&mut self, u: Node, from: u32, to: u32) {
        // the name each entry brings in: the last of its path, or after `as`
        fn entries<'t>(n: Node<'t>, out: &mut Vec<Node<'t>>) {
            let trees: Vec<_> = n.children().filter(|c| !c.is_token()).collect();
            let last = n.children().filter(|c| c.kind() == Kind::Ident).last();
            if trees.is_empty() {
                out.extend(last);
            } else if let Some(l) = last.filter(|l| trees.iter().all(|t| t.index() < l.index())) {
                out.push(l);
            } else {
                trees.into_iter().for_each(|t| entries(t, out));
            }
        }
        let mut names = Vec::new();
        entries(u, &mut names);
        for x in names {
            self.out.push(Binding { decl: x.index(), space: Space::Both, at: vec![(from, to)], import: true });
        }
    }
}

/// Whether `n` is the argument of `Any`. The name could mean something else;
/// what it means is a question for the declarations outside.
fn of_any(n: Node, text: &str) -> bool {
    let args = n.parent().filter(|p| p.kind() == Kind::GenericArgs);
    let segment = args.and_then(|a| a.parent());
    segment.and_then(|s| s.child(Kind::Ident)).is_some_and(|x| x.text(text) == "Any")
}

fn operator<'t>(n: Node, text: &'t str) -> Option<&'t str> {
    let toks: Vec<_> = n.children().filter(|c| c.is_token()).collect();
    let (a, b) = (toks.first()?, toks.last()?);
    let op = &text[a.span().start as usize..b.span().end as usize];
    matches!(op, "&&" | "||" | "==>").then_some(op)
}
