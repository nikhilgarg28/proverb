mod program;

use super::*;
use std::rc::Rc;

// Identity comes from the definition's resolved annotations, including
// for empty lists. A singleton fragment is a valid entry of a list.
// A list of length one is still a list.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    One(K),
    Items,
    Fields,
    Variants,
}

impl Kind {
    fn of(w: &World, uses: &Uses, t: Node<'_>) -> Option<Self> {
        if t.kind() != K::PathType
            || segment(t)?.child(K::GenericArgs).is_some()
            || t.child(K::ValueArgs).is_some()
        {
            return None;
        }
        let id = item(uses, t)?;
        if w.is_lang(id, "macros.field") {
            Some(Self::One(K::Field))
        } else if w.is_lang(id, "macros.fields") {
            Some(Self::Fields)
        } else if w.is_lang(id, "macros.variant") {
            Some(Self::One(K::Variant))
        } else if w.is_lang(id, "macros.variants") {
            Some(Self::Variants)
        } else {
            result_kind(w, id)
        }
    }

    fn accepts(self, value: Self) -> bool {
        self == value
            || matches!(
                (self, value),
                (
                    Self::Items,
                    Self::One(K::StructItem | K::EnumItem | K::FnItem | K::ImplItem)
                ) | (Self::Fields, Self::One(K::Field))
                    | (Self::Variants, Self::One(K::Variant))
            )
    }
}

#[derive(Clone)]
pub(super) enum Piece<'a> {
    Fixed(Rc<Header<'a>>),
    Selected(Rc<Header<'a>>, u32),
    Each {
        at: u32,
        source: K,
        body: Rc<[Rc<Header<'a>>]>,
    },
}

impl<'a> Piece<'a> {
    fn fixed(self) -> Option<Rc<Header<'a>>> {
        match self {
            Self::Fixed(h) => Some(h),
            Self::Selected(..) | Self::Each { .. } => None,
        }
    }
    fn origin(&self) -> u32 {
        match self {
            Self::Selected(h, _) | Self::Fixed(h) => h.decl.index(),
            Self::Each { at, .. } => *at,
        }
    }
}

/// The source axis and the definition-site identity of the iteration
/// variable. A variant has a name but no single field type.
#[derive(Clone, Copy)]
pub(super) struct Binding {
    variable: u32,
    source: K,
}

impl Binding {
    pub(super) fn property(self, uses: &Uses, text: &str, expr: Node<'_>, name: &str) -> bool {
        expr.kind() == K::FieldExpr
            && expr.child(K::Ident).is_some_and(|n| n.text(text) == name)
            && expr.child(K::PathExpr).is_some_and(|path| {
                matches!(binding(uses, path), Some(Def::Local(l)) if l.kind == LocalKind::Let && l.decl == self.variable)
                    && segment(path).is_some_and(|s| s.child(K::GenericArgs).is_none())
            })
    }
}

pub(super) type Pieces<'a> = Vec<Piece<'a>>;
pub(super) type Outputs<'a> = Vec<Rc<Header<'a>>>;

struct Value<'a> {
    mutable: bool,
    ty: Kind,
    pieces: Pieces<'a>,
}

struct Scope<'a, 'w> {
    world: &'w World,
    text: &'a SourceText,
    uses: &'w Uses,
    input: Input,
    locals: FastMap<u32, Value<'a>>,
    lengths: FastMap<u32, functions::Modes>,
    iteration: Option<Binding>,
}

pub(super) fn check<'a>(
    world: &World,
    uses: &Uses,
    text: &'a SourceText,
    input: Input,
    block: Node<'a>,
    result: Kind,
    fallible: bool,
) -> Option<Definition<'a>> {
    let mut scope = Scope {
        world,
        uses,
        text,
        input,
        locals: FastMap::default(),
        lengths: FastMap::default(),
        iteration: None,
    };
    scope.program(block, result, fallible)
}

// The evaluator selected the quotation and computed its label. Only
// signature-dependent substitutions remain for the placement pass.
pub(super) fn forwarded<'a>(
    world: &'a World,
    uses: &Uses,
    entry: ItemId,
    file: FileId,
    node: u32,
    name: &str,
    constant: Option<u64>,
) -> Option<Header<'a>> {
    let owner = world.item(entry);
    let source = world.file(file);
    let decl = source.parsed.tree.node(node);
    let root = source.parsed.tree.node(owner.node);
    if owner.file != file || !(root.index()..root.end_index()).contains(&node) {
        return None;
    }
    let input @ Input::Function(_) = parameter(world, uses, root)? else {
        return None;
    };
    let scope = Scope {
        world,
        uses,
        text: &source.text,
        input,
        locals: FastMap::default(),
        lengths: FastMap::default(),
        iteration: None,
    };
    let mut changes = Vec::new();
    if let Some(value) = constant {
        let mut holes = decl
            .child(K::Block)?
            .subtree()
            .filter(|n| n.kind() == K::Splice);
        changes.push(Change {
            root: holes.next()?,
            how: Replacement::Usize(value),
        });
        if holes.next().is_some() {
            return None;
        }
    }
    scope.function(decl, None, &mut changes)?;
    Some(Header {
        text: &source.text,
        decl,
        name: decl.child(K::Ident).or_else(|| decl.child(K::Splice))?,
        parts: vec![Part::Text(name.to_owned())],
        receiver: None,
        members: None,
        changes,
    })
}

impl<'a> Scope<'a, '_> {
    fn entries(&self, ty: Kind, list: Node<'a>, iteration: Option<Binding>) -> Option<Pieces<'a>> {
        let mut pieces = Vec::new();
        let mut seen = FastSet::default();
        let mut add = |entry: Piece<'a>| {
            // Repeating the identical entry can only produce a duplicate
            // declaration. Reject it before growing the flattened list.
            if !seen.insert(entry.origin()) {
                return None;
            }
            pieces.push(entry);
            Some(())
        };
        for n in list.children().filter(|n| !n.is_token()) {
            if n.kind() == K::Splice {
                let expr = one(n)?;
                if expr.kind() == K::ForExpr && iteration.is_none() {
                    add(self.repeat(ty, expr)?)?;
                    continue;
                }
                let value = self.read(expr)?;
                if !ty.accepts(value.ty) {
                    return None;
                }
                for piece in &value.pieces {
                    add(piece.clone())?;
                }
            } else {
                if !ty.accepts(Kind::One(n.kind())) {
                    return None;
                }
                add(Piece::Fixed(Rc::new(self.header(n, iteration)?)))?;
            }
        }
        if matches!(ty, Kind::One(_)) && pieces.len() != 1 {
            return None;
        }
        let mut names = FastSet::default();
        for entry in &pieces {
            if let Piece::Fixed(entry) = entry
                && entry.receiver.is_none()
                && !names.insert((entry.decl.kind() == K::FnItem, &entry.parts))
            {
                return None;
            }
        }
        Some(pieces)
    }

    // Check the body once even for an empty subject. Only the iteration
    // order and concrete observations are supplied at the use.
    fn loop_binding(&self, expr: Node<'a>) -> Option<Binding> {
        let Input::Subject {
            kind: Some(subject),
            value: at,
            ..
        } = self.input
        else {
            return None;
        };
        let (source, name) = match subject {
            K::StructItem => (K::FieldList, "fields"),
            K::EnumItem => (K::VariantList, "variants"),
            _ => return None,
        };
        let field = expr.child(K::FieldExpr)?;
        let object = field.child(K::PathExpr)?;
        if field.child(K::Ident)?.text(self.text) != name
            || segment(object)?.child(K::GenericArgs).is_some()
            || !matches!(binding(self.uses, object), Some(Def::Local(l)) if l.kind == LocalKind::Param && l.decl == at)
        {
            return None;
        }
        let variable = expr.child(K::IdentPat)?.only_child()?;
        if variable.kind() != K::Ident {
            return None;
        }
        Some(Binding {
            variable: variable.index(),
            source,
        })
    }
    fn repeat(&self, ty: Kind, expr: Node<'a>) -> Option<Piece<'a>> {
        let Binding { source, variable } = self.loop_binding(expr)?;
        let list = match ty {
            Kind::Fields => K::FieldList,
            Kind::Variants => K::VariantList,
            Kind::Items => K::ItemList,
            _ => return None,
        };
        let body = self.entries(
            ty,
            expr.child(K::TemplateExpr)?.child(list)?,
            Some(Binding { variable, source }),
        )?;
        Some(Piece::Each {
            at: expr.index(),
            source,
            body: body
                .into_iter()
                .map(Piece::fixed)
                .collect::<Option<Outputs>>()?
                .into(),
        })
    }
    // Resolve the spine around the hole even when the subject has no
    // fields. The type pass validates the generic bounds once against
    // the merged written signatures, including in unused templates.
    fn field_type(&self, root: Node<'a>, b: Binding) -> Option<Change<'a>> {
        let (spine, t) = field_spine(root, |t| item(self.uses, t), self.world)?;
        if b.source != K::FieldList
            || t.kind() != K::MacroType
            || !b.property(self.uses, self.text, one(t.child(K::Splice)?)?, "ty")
        {
            return None;
        }
        Some(Change {
            root,
            how: Replacement::Type(spine),
        })
    }

    // Check which bindings can survive placement. The ordinary type
    // checker handles the signature and body, even if never used.
    fn function(
        &self,
        decl: Node<'a>,
        iteration: Option<Binding>,
        changes: &mut Vec<Change<'a>>,
    ) -> Option<()> {
        let params = decl.child(K::Params)?;
        let forwarded = if params.child(K::Splice).is_some() {
            let Input::Function(p) = self.input else {
                return None;
            };
            if !p.field(self.uses, self.text, one(one(params)?)?, "signature")
                || decl.child(K::Ret).is_some()
            {
                return None;
            }
            Some(p)
        } else {
            None
        };
        let receiver = params.child(K::SelfParam);
        if receiver.is_some_and(|p| p.child(K::Colon).is_some()) {
            return None;
        }
        let local = |p: Node<'_>| {
            let Some(name) = p.only_child().and_then(|s| s.only_child()) else {
                return false;
            };
            matches!(self.uses.def(name.index()), Some(Def::Local(l))
            if matches!(l.kind, LocalKind::Param | LocalKind::SelfValue | LocalKind::Let)
            && (decl.index()..decl.end_index()).contains(&l.decl))
        };
        for node in decl
            .children()
            .filter(|c| !c.is_token() && !matches!(c.kind(), K::Vis | K::Splice))
        {
            let mut after = 0;
            for t in node.subtree().filter(|t| !t.is_token()) {
                if t.index() < after {
                    continue;
                }
                if matches!(t.kind(), K::MacroType | K::PathType | K::Splice)
                    && changes
                        .binary_search_by_key(&t.index(), |hole| hole.root.index())
                        .is_ok()
                {
                    after = t.end_index();
                    continue;
                }
                if t.kind() == K::Splice
                    && let Some(modes) = self.length(one(t)?)
                {
                    changes.push(Change {
                        root: t,
                        how: Replacement::Length(modes),
                    });
                    after = t.end_index();
                    continue;
                }
                if let Some(parameter) = forwarded {
                    if let Some(repeat) = t.child(K::Splice).and_then(|s| s.child(K::ForExpr))
                        && t.kind() == K::ExprStmt
                        && one(t)?.kind() == K::Splice
                    {
                        let table = functions::ByMode::read(
                            self.world, self.uses, self.text, parameter, repeat,
                        )?;
                        changes.push(Change {
                            root: t,
                            how: Replacement::ByMode(Box::new(table)),
                        });
                        after = t.end_index();
                        continue;
                    }
                    // A forwarded signature has its own binders. Rename
                    // quoted let bindings and their resolved uses together
                    // so they cannot capture a forwarded argument.
                    if t.kind() == K::IdentPat {
                        let name = t.child(K::Ident)?;
                        changes.push(Change {
                            root: name,
                            how: Replacement::Local(name.index()),
                        });
                        continue;
                    }
                    if t.index() == params.index() {
                        changes.push(Change {
                            root: t,
                            how: Replacement::Signature,
                        });
                        after = t.end_index();
                        continue;
                    }
                    if t.kind() == K::Splice
                        && parameter.field(self.uses, self.text, one(t)?, "name")
                    {
                        changes.push(Change {
                            root: t,
                            how: Replacement::NameLiteral,
                        });
                        after = t.end_index();
                        continue;
                    }
                    if t.kind() == K::CallExpr && t.child(K::Splice).is_some() {
                        parameter.forwards(self.uses, self.text, t)?;
                        changes.push(Change {
                            root: t.child(K::Splice)?,
                            how: Replacement::Function,
                        });
                        changes.push(Change {
                            root: one(t.child(K::Args)?)?,
                            how: Replacement::Arguments,
                        });
                        after = t.end_index();
                        continue;
                    }
                }
                match t.kind() {
                    K::PathType if primitive(self.uses, t) => {}
                    K::PathType
                        if receiver.is_some()
                            && t.only_child().and_then(|s| s.only_child()).is_some_and(
                                |name| self.uses.def(name.index()) == Some(Def::SelfType),
                            ) => {}
                    K::FieldExpr
                        if receiver.is_some()
                            && iteration.is_some()
                            && t.child(K::Splice).is_some() => {}
                    K::Splice if t.parent()?.kind() == K::FieldExpr => {
                        let value = self.read(one(t)?)?;
                        let [Piece::Fixed(slot)] = value.pieces.as_slice() else {
                            return None;
                        };
                        if value.ty != Kind::One(K::Field) || slot.changes.is_empty() {
                            return None;
                        }
                        changes.push(Change {
                            root: t,
                            how: Replacement::Selector(slot.clone()),
                        });
                        after = t.end_index();
                    }
                    // A copied signature already supplies both clauses.
                    // A written one binds its own parameters in proofs.
                    K::Needs | K::Gives if forwarded.is_none() => {
                        functions::local_proofs(self.uses, decl, t)?;
                        after = t.end_index();
                    }
                    K::ProveExpr if t.parent()?.kind() == K::ExprStmt => {
                        functions::local_proofs(self.uses, decl, t)?;
                        after = t.end_index();
                    }
                    K::PathExpr if local(t) => {
                        let name = t.only_child()?.only_child()?;
                        if forwarded.is_some()
                            && let Some(Def::Local(l)) = self.uses.def(name.index())
                            && l.kind == LocalKind::Let
                        {
                            changes.push(Change {
                                root: name,
                                how: Replacement::Local(l.decl),
                            });
                        }
                    }
                    K::PathExpr => {
                        let name = t.only_child()?.only_child()?;
                        let def = self.uses.def(name.index())?;
                        match def {
                            // The original use has already passed
                            // visibility checks at its definition.
                            Def::Item(id)
                                if matches!(
                                    self.world.item(id).kind,
                                    crate::ItemKind::Fn | crate::ItemKind::Const
                                ) => {}
                            Def::Variant(id, _)
                                if self.world.item(id).vis == crate::Vis::Public => {}
                            _ => return None,
                        }
                        changes.push(Change {
                            root: t,
                            how: Replacement::Callee(def),
                        });
                        after = t.end_index();
                    }
                    // The ordinary checker owns runtime syntax. Only
                    // boundaries that introduce names or require staging
                    // must be understood by this traversal.
                    K::PathType
                    | K::Splice
                    | K::TemplateExpr
                    | K::BangExpr
                    | K::Needs
                    | K::Gives
                    | K::Attr
                    | K::FnItem
                    | K::MacroItem
                    | K::TrustedNote
                    | K::Trusted
                    | K::Extern
                    | K::MacroType => return None,
                    _ => {}
                }
            }
        }
        decl.child(K::Block)?;
        Some(())
    }

    fn implementation(&self, decl: Node<'a>) -> Option<Header<'a>> {
        let mut nodes = decl.children().filter(|n| !n.is_token());
        let ty = nodes.next()?;
        let list = nodes.next()?;
        if ty.kind() != K::MacroType
            || list.kind() != K::ItemList
            || nodes.next().is_some()
            || decl.child(K::For).is_some()
        {
            return None;
        }
        let field = one(ty.child(K::Splice)?)?;
        if field.kind() != K::FieldExpr || field.child(K::Ident)?.text(self.text) != "ty" {
            return None;
        }
        let value = self.read(field.child(K::PathExpr)?)?;
        let [Piece::Fixed(receiver)] = value.pieces.as_slice() else {
            return None;
        };
        if !matches!(value.ty, Kind::One(K::StructItem | K::EnumItem)) {
            return None;
        }
        let methods = self.entries(Kind::Items, list, None)?;
        // An empty input cannot hide a reference to a field the macro
        // never places. Require the exact field from the same iteration,
        // even if a different field would happen to have the same name.
        let mut slots = FastSet::default();
        if let Some((_, members)) = &receiver.members {
            for piece in members {
                if let Piece::Each { at, body, .. } = piece {
                    slots.extend(body.iter().map(|f| (*at, f.decl.index())));
                }
            }
        }
        let method = |h: &Rc<Header<'_>>, at: Option<u32>| {
            h.decl.kind() == K::FnItem
                && h.changes.iter().all(|change| match &change.how {
                    Replacement::Selector(slot) => {
                        at.is_some_and(|at| slots.contains(&(at, slot.decl.index())))
                    }
                    _ => true,
                })
        };
        if !methods.iter().all(|m| match m {
            Piece::Selected(..) => false,
            Piece::Fixed(h) => method(h, None),
            Piece::Each { at, body, .. } => body.iter().all(|h| method(h, Some(*at))),
        }) {
            return None;
        }
        Some(Header {
            text: self.text,
            decl,
            name: ty,
            parts: receiver.parts.clone(),
            receiver: Some(receiver.decl.index()),
            members: Some((list, methods)),
            changes: Vec::new(),
        })
    }

    fn header(&self, decl: Node<'a>, iteration: Option<Binding>) -> Option<Header<'a>> {
        let mut members = None;
        let mut changes = Vec::new();
        let list = match decl.kind() {
            K::ImplItem if iteration.is_none() => return self.implementation(decl),
            K::Field | K::Variant => {
                if decl.kind() == K::Field
                    && let Some(t) = decl.children().find(|c| c.kind().is_type_node())
                    && t.subtree().any(|c| c.kind() == K::MacroType)
                {
                    changes.push(self.field_type(t, iteration?)?);
                }
                closed_member(self.world, self.uses, self.input, decl, &mut changes)?;
                None
            }
            K::FnItem if decl.child(K::Logic).is_none() => {
                if let Some(b) = iteration {
                    // Parameters and results share the same abstract type
                    // when their projections resolve to the same binder.
                    for n in decl
                        .children()
                        .filter(|t| matches!(t.kind(), K::Params | K::Ret))
                    {
                        let mut after = 0;
                        for ty in n.subtree() {
                            if ty.index() < after {
                                continue;
                            }
                            if ty.kind() == K::MacroType
                                || (ty.kind() == K::PathType
                                    && segment(ty)?.child(K::GenericArgs).is_some())
                            {
                                changes.push(self.field_type(ty, b)?);
                                after = ty.end_index();
                            }
                        }
                    }
                }
                self.function(decl, iteration, &mut changes)?;
                Some(K::Block)
            }
            K::StructItem if decl.child(K::TupleFieldList).is_some() => {
                for f in decl
                    .child(K::TupleFieldList)?
                    .children()
                    .filter(|f| !f.is_token())
                {
                    if f.kind() != K::TupleField {
                        return None;
                    }
                    closed_member(self.world, self.uses, self.input, f, &mut changes)?;
                }
                Some(K::TupleFieldList)
            }
            K::StructItem if decl.child(K::Semi).is_some() => Some(K::FieldList),
            K::StructItem | K::EnumItem => {
                let (list, ty) = if decl.kind() == K::StructItem {
                    (K::FieldList, Kind::Fields)
                } else {
                    (K::VariantList, Kind::Variants)
                };
                let node = decl.child(list)?;
                let entries = self.entries(ty, node, None)?;
                if node.subtree().any(|n| n.kind() == K::Splice)
                    || entries
                        .iter()
                        .any(|piece| matches!(piece, Piece::Fixed(h) if !h.changes.is_empty()))
                {
                    members = Some((node, entries));
                }
                Some(list)
            }
            _ => return None,
        };
        if decl.child(K::Extern).is_some()
            || list.is_some_and(|list| {
                decl.children().any(|c| {
                    !c.is_token()
                        && c.kind() != list
                        && !matches!(c.kind(), K::Vis | K::Splice)
                        && !(decl.kind() == K::FnItem
                            && matches!(c.kind(), K::Params | K::Ret | K::Needs | K::Gives))
                })
            })
            || decl
                .child(K::Vis)
                .is_some_and(|v| v.child(K::LParen).is_some())
        {
            return None;
        }
        let (name, parts) = if let Some(name) = decl.child(K::Ident) {
            (name, vec![Part::Text(name.text(self.text).to_owned())])
        } else {
            let hole = decl.child(K::Splice)?;
            (
                hole,
                spelling(
                    self.world,
                    self.uses,
                    self.input,
                    iteration,
                    self.text,
                    one(hole)?,
                )?,
            )
        };
        Some(Header {
            text: self.text,
            decl,
            name,
            parts,
            receiver: None,
            members,
            changes,
        })
    }
}

pub(super) struct Change<'a> {
    pub root: Node<'a>,
    pub how: Replacement<'a>,
}

pub(super) enum Replacement<'a> {
    Local(u32),
    Subject,
    Signature,
    NameLiteral,
    Length(functions::Modes),
    Usize(u64),
    ByMode(Box<functions::ByMode<'a>>),
    Function,
    Arguments,
    // The constructor path around a projection, outermost first.
    Type(Vec<(Node<'a>, Node<'a>, Option<ItemId>)>),
    // A field value, never just the spelling of the generated name.
    Selector(Rc<Header<'a>>),
    InputType(u32),
    InputSelector(u32),
    Receiver,
    FieldName(std::sync::Arc<str>),
    // A use of a function or constructor resolved at definition time.
    Callee(Def),
    Derives(Vec<(Node<'a>, Def, bool)>),
}

pub(super) fn closed_member<'a>(
    world: &World,
    uses: &Uses,
    input: Input,
    field: Node<'a>,
    changes: &mut Vec<Change<'a>>,
) -> Option<()> {
    for part in field.children().filter(|p| !p.is_token()) {
        if changes
            .last()
            .is_some_and(|t| part.index() == t.root.index())
        {
            continue;
        }
        match part.kind() {
            K::Vis if field.kind() != K::Variant && part.child(K::LParen).is_none() => continue,
            K::Splice
                if matches!(field.kind(), K::Field | K::Variant)
                    && field.child(K::Ident).is_none()
                    && field.child(K::Splice)?.index() == part.index() =>
            {
                continue;
            }
            _ => {}
        }
        for t in part.subtree().filter(|n| !n.is_token()) {
            if matches!(t.kind(), K::TupleType | K::PathSeg | K::GenericArgs) || primitive(uses, t)
            {
                continue;
            }
            // A closed field can have the same nominal constructors as
            // a projected field. Bind only each head, leaving arguments
            // free to contain tuples, other constructors or the subject.
            if t.kind() == K::PathType
                && let Some(id) = item(uses, t)
            {
                let seg = t.only_child()?;
                let adt = world.item(id);
                if !matches!(adt.kind, crate::ItemKind::Struct | crate::ItemKind::Enum)
                    || adt.vis != crate::Vis::Public
                    || seg.child(K::GenericArgs).is_some_and(|args| {
                        args.children()
                            .any(|c| !c.is_token() && !c.kind().is_type_node())
                    })
                {
                    return None;
                }
                changes.push(Change {
                    root: seg.child(K::Ident)?,
                    how: Replacement::Callee(Def::Item(id)),
                });
                continue;
            }
            let Input::Subject { formal, .. } = input else {
                return None;
            };
            if t.kind() != K::PathType
                || t.only_child()?.only_child()?.kind() != K::Ident
                || !matches!(binding(uses, t), Some(Def::Local(l)) if l.kind == LocalKind::Generic && l.decl == formal)
            {
                return None;
            }
            changes.push(Change {
                root: t,
                how: Replacement::Subject,
            });
        }
    }
    Some(())
}

type FieldSpine<'a> = (Vec<(Node<'a>, Node<'a>, Option<ItemId>)>, Node<'a>);

/// Keep the definition-site identity of every constructor wrapping
/// the projected field type, including when the input is supplied by a helper.
pub(super) fn field_spine<'a>(
    root: Node<'a>,
    mut resolve: impl FnMut(Node<'a>) -> Option<ItemId>,
    world: &World,
) -> Option<FieldSpine<'a>> {
    let mut spine = Vec::new();
    let mut t = root;
    while t.kind() == K::PathType {
        let seg = t.only_child()?;
        let args = seg.child(K::GenericArgs)?;
        let arg = one(args)?;
        let id = resolve(t)?;
        let adt = world.item(id);
        if seg.kind() != K::PathSeg
            || !matches!(adt.kind, crate::ItemKind::Struct | crate::ItemKind::Enum)
            || adt.vis != crate::Vis::Public
        {
            return None;
        }
        spine.extend([(t, seg, Some(id)), (seg, args, None), (args, arg, None)]);
        t = arg;
    }
    Some((spine, t))
}

/// Store paths as syntax identities. Only a subject depends on the
/// caller. Named types keep the binding read while checking the quote.
pub(super) fn field_paths(changes: Vec<Change<'_>>) -> Option<Vec<(u32, Option<ItemId>)>> {
    changes
        .into_iter()
        .map(|c| {
            let id = match c.how {
                Replacement::Subject => None,
                Replacement::Callee(Def::Item(id)) => Some(id),
                _ => return None,
            };
            Some((c.root.index(), id))
        })
        .collect()
}

/// A checked type quotation keeps its source identity and the precise
/// paths bound by the helper's subject parameter. Its name is an ordinary
/// guest operand, evaluated independently on each execution.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Record {
    pub file: FileId,
    pub node: u32,
    pub field_paths: Vec<(u32, Option<ItemId>)>,
    pub derives: Vec<(u32, Def)>,
    pub choice_operands: Vec<u32>,
}

impl Record {
    pub fn check(
        resolved: &crate::Resolved,
        file: FileId,
        owner: Node<'_>,
        decl: Node<'_>,
    ) -> Option<Self> {
        let uses = &resolved.files[file.0 as usize].uses;
        let input = parameter(&resolved.world, uses, owner).unwrap_or(Input::None);
        if !matches!(decl.kind(), K::StructItem | K::EnumItem)
            || decl.children().any(|n| {
                !n.is_token()
                    && !matches!(
                        n.kind(),
                        K::Vis
                            | K::Splice
                            | K::Bounds
                            | K::FieldList
                            | K::TupleFieldList
                            | K::VariantList
                    )
            })
            || decl
                .child(K::Vis)
                .is_some_and(|v| v.child(K::LParen).is_some())
        {
            return None;
        }
        let mut changes = Vec::new();
        // Derives precede the record name. Keep their resolved paths
        // separate from field substitutions when making the header.
        let mut derives = Vec::new();
        let mut choice_operands = Vec::new();
        for list in decl.children().filter(|n| n.kind() == K::Bounds) {
            for bound in list.children().filter(|n| !n.is_token()) {
                let path = one(bound)?;
                if path.kind() == K::MacroType {
                    choice_operands.push(one(path.child(K::Splice)?)?.index());
                    continue;
                }
                if path.kind() != K::PathType || path.only_child()?.only_child()?.kind() != K::Ident
                {
                    return None;
                }
                let def = binding(uses, path)?;
                if !matches!(def, Def::Item(_) | Def::Builtin(_)) {
                    return None;
                }
                derives.push((path.index(), def));
            }
        }
        let mut names = FastSet::default();
        let list = decl
            .child(K::FieldList)
            .or_else(|| decl.child(K::TupleFieldList))
            .or_else(|| decl.child(K::VariantList))?;
        for field in list.children().filter(|n| !n.is_token()) {
            match field.kind() {
                K::Field | K::Variant => {
                    let name = field.child(K::Ident)?.text(&resolved.world.file(file).text);
                    if !names.insert(name) {
                        return None;
                    }
                }
                K::TupleField => {}
                K::Splice if matches!(list.kind(), K::FieldList | K::VariantList) => continue,
                _ => return None,
            }
            closed_member(&resolved.world, uses, input, field, &mut changes)?;
        }
        Some(Self {
            file,
            node: decl.index(),
            field_paths: field_paths(changes)?,
            derives,
            choice_operands,
        })
    }
}

/// Recover only the closed output headers of a tail quotation for
/// diagnostics. An empty local scope prevents evaluation of earlier
/// statements or guesses about the values they bind.
pub(super) fn pending<'a>(
    world: &World,
    uses: &Uses,
    text: &'a SourceText,
    decl: Node<'a>,
    result: Kind,
) -> Option<Definition<'a>> {
    let input = parameter(world, uses, decl)?;
    let block = decl.child(K::Block)?;
    if block.subtree().any(|n| n.kind() == K::ReturnExpr) {
        return None;
    }
    let tail = block.children().filter(|n| !n.is_token()).last()?;
    if tail.kind() != K::ExprStmt || tail.child(K::Semi).is_some() {
        return None;
    }
    let quote = one(tail)?;
    if quote.kind() != K::TemplateExpr {
        return None;
    }
    let scope = Scope {
        world,
        uses,
        text,
        input,
        locals: FastMap::default(),
        lengths: FastMap::default(),
        iteration: None,
    };
    let outputs = scope
        .entries(result, quote, None)?
        .into_iter()
        .map(Piece::fixed)
        .collect::<Option<_>>()?;
    Some(Definition {
        input,
        outputs,
        refusals: vec![],
    })
}
