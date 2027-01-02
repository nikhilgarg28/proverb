//! The checked evaluator returns declaration identities and evaluated
//! names. Placement consumes them in order, under the ordinary batch's
//! name claims and source origins.
use super::*;
use std::sync::Arc;

/// The optional scalar is required for a constant and forbidden on a
/// record. Check the declaration kind again when placing the result.
pub type NamedRecord = (
    Record,
    Arc<str>,
    Option<u64>,
    Vec<Vec<NamedField>>,
    Vec<Vec<u32>>,
);
pub type NamedField = (FieldSite, Arc<str>, Option<u32>);

/// Recheck a bound expression against the actual variant at each use.
/// The expression handle is local to this evaluation, never a name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadOrigin {
    pub variant: u32,
    pub arity: u32,
    pub handle: u32,
}

/// A guest may reuse an implementation for another subject with the
/// same observable fields. Recheck these ordinals on each actual subject.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldRequirement {
    pub payload: Option<PayloadOrigin>,
    pub field: u32,
    pub site: std::sync::Arc<RequirementSite>,
    pub message: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RequirementSite {
    #[serde(default)]
    pub message: bool,
    /// Resolved trait paths for an expression witness. Field requests
    /// instead carry a subject slot checked by the closure linker.
    #[serde(default)]
    pub expression: Option<Vec<String>>,
    pub name: std::sync::Arc<str>,
    pub traits: Vec<ItemId>,
    pub discard: bool,
    #[serde(default)]
    pub copy: bool,
}

/// An effect from a call whose result was not selected as a method.
/// None denotes the input record, otherwise the unique returned record.
#[derive(Clone, Debug)]
pub struct Demand {
    pub request: Invocation,
    pub record: Option<Arc<str>>,
    pub requirement: FieldRequirement,
}

pub enum NamedDeclaration {
    Require(Demand),
    Value(NamedRecord),
    Function(NamedMethod),
    Forwarded {
        constant: Option<u64>,
        file: FileId,
        node: u32,
        name: Arc<str>,
    },
    Trait {
        name: Arc<str>,
        site: Arc<str>,
    },
    Inherent {
        file: FileId,
        node: u32,
        receiver: u32,
        name: Arc<str>,
        methods: Vec<NamedMethod>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MethodCapture {
    Subject,
    Receiver,
    Input(u32),
    Selector(Arc<str>),
}

enum MethodChange {
    Definition(Def),
    Hole(MethodCapture),
}

/// A method keeps its definition-site references. The final resolver
/// rebinds its own parameters, locals and Self in the placed impl.
pub struct NamedMethod {
    file: FileId,
    node: u32,
    name: Arc<str>,
    paths: Vec<(u32, MethodChange)>,
}

impl NamedMethod {
    pub fn checked(
        resolved: &crate::Resolved,
        file: FileId,
        node: u32,
        name: Arc<str>,
        captures: &[MethodCapture],
    ) -> Option<Self> {
        let decl = resolved.world.file(file).parsed.tree.node(node);
        let uses = &resolved.files[file.0 as usize].uses;
        let label = decl.child(K::Ident).or_else(|| decl.child(K::Splice))?;
        let mut paths = vec![];
        let mut captures = captures.iter();
        let mut skip = 0;
        for n in decl.subtree().filter(|n| !n.is_token()) {
            if n.index() < skip || (label.index()..label.end_index()).contains(&n.index()) {
                continue;
            }
            match n.kind() {
                K::Splice | K::MacroType => {
                    let capture = captures.next()?;
                    match (n.kind(), capture) {
                        (
                            K::MacroType,
                            MethodCapture::Input(_)
                            | MethodCapture::Subject
                            | MethodCapture::Receiver,
                        ) => (),
                        (K::Splice, MethodCapture::Input(_) | MethodCapture::Selector(_))
                            if n.parent()?.kind() == K::FieldExpr => {}
                        _ => return None,
                    }
                    skip = n.end_index();
                    paths.push((n.index(), MethodChange::Hole(capture.clone())));
                }
                K::PathExpr | K::PathType => {
                    let seg = n.only_child().filter(|p| p.kind() == K::PathSeg)?;
                    if seg.child(K::SelfUpper).is_some() || seg.child(K::SelfLower).is_some() {
                        continue;
                    }
                    let ident = seg.child(K::Ident)?;
                    match uses.def(ident.index())? {
                        def @ (Def::Item(_) | Def::Variant(_, _) | Def::Builtin(_)) => {
                            paths.push((ident.index(), MethodChange::Definition(def)))
                        }
                        Def::Local(l) if (decl.index()..decl.end_index()).contains(&l.decl) => (),
                        Def::SelfType => (),
                        _ => return None,
                    }
                }
                _ => (),
            }
        }
        if captures.next().is_some() {
            return None;
        }
        Some(Self {
            file,
            node,
            name,
            paths,
        })
    }

    fn header<'a>(self, world: &'a World) -> Option<std::rc::Rc<Header<'a>>> {
        let file = world.files.get(self.file.0 as usize)?;
        let decl = file
            .parsed
            .tree
            .all()
            .find(|n| n.index() == self.node && n.kind() == K::FnItem)?;
        let label = decl.child(K::Ident).or_else(|| decl.child(K::Splice))?;
        let mut nodes = decl.subtree();
        let changes = self
            .paths
            .into_iter()
            .map(|(id, change)| {
                let root = nodes.find(|n| n.index() == id)?;
                let how = match (root.kind(), change) {
                    (K::Ident, MethodChange::Definition(def)) => Replacement::Callee(def),
                    (K::MacroType, MethodChange::Hole(MethodCapture::Subject)) => {
                        Replacement::Subject
                    }
                    (K::MacroType, MethodChange::Hole(MethodCapture::Receiver)) => {
                        Replacement::Receiver
                    }
                    (K::Splice, MethodChange::Hole(MethodCapture::Input(i))) => {
                        Replacement::InputSelector(i)
                    }
                    (K::MacroType, MethodChange::Hole(MethodCapture::Input(i))) => {
                        Replacement::InputType(i)
                    }
                    (K::Splice, MethodChange::Hole(MethodCapture::Selector(name))) => {
                        Replacement::FieldName(name)
                    }
                    _ => return None,
                };
                Some(fragments::Change { root, how })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(std::rc::Rc::new(Header {
            text: &file.text,
            decl,
            name: label,
            parts: vec![Part::Text(self.name.to_string())],
            receiver: None,
            changes,
            members: None,
        }))
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct FieldSite {
    file: FileId,
    node: u32,
    // None denotes a closed type. An empty path projects the input type directly.
    constructors: Option<Vec<ItemId>>,
    field_paths: Vec<(u32, Option<ItemId>)>,
}

impl FieldSite {
    pub fn check<'a>(
        resolved: &crate::Resolved,
        file: FileId,
        field: Node<'a>,
    ) -> Option<(Self, Option<Node<'a>>)> {
        let uses = &resolved.files[file.0 as usize].uses;
        if field.kind() == K::Field
            && field.children().any(|n| {
                !n.is_token()
                    && !n.kind().is_type_node()
                    && n.kind() != K::Splice
                    && !(n.kind() == K::Vis && n.child(K::LParen).is_none())
            })
        {
            return None;
        }
        let root = if field.kind() == K::Variant {
            field
        } else {
            field.children().find(|n| n.kind().is_type_node())?
        };
        if field.kind() == K::Variant || !root.subtree().any(|n| n.kind() == K::MacroType) {
            let mut changes = Vec::new();
            fragments::closed_member(&resolved.world, uses, Input::None, field, &mut changes)?;
            return Some((
                Self {
                    file,
                    node: field.index(),
                    constructors: None,
                    field_paths: fragments::field_paths(changes)?,
                },
                None,
            ));
        }
        let (spine, hole) = fragments::field_spine(root, |t| item(uses, t), &resolved.world)?;
        if hole.kind() != K::MacroType {
            return None;
        }
        let constructors = spine.into_iter().filter_map(|(_, _, id)| id).collect();
        Some((
            Self {
                file,
                node: field.index(),
                constructors: Some(constructors),
                field_paths: vec![],
            },
            Some(hole.child(K::Splice)?),
        ))
    }

    fn selected<'a>(
        &self,
        w: &'a World,
        expected: K,
        name: &str,
        input: Option<u32>,
    ) -> Option<Piece<'a>> {
        let file = w.files.get(self.file.0 as usize)?;
        let decl = file
            .parsed
            .tree
            .all()
            .find(|n| n.index() == self.node && n.kind() == expected)?;
        let label = decl.child(K::Ident).or_else(|| decl.child(K::Splice))?;
        if label.kind() == K::Ident && label.text(&file.text) != name {
            return None;
        }
        let root = if decl.kind() == K::Variant {
            decl
        } else {
            decl.children().find(|n| n.kind().is_type_node())?
        };
        let mut header = Header {
            text: &file.text,
            decl,
            name: label,
            parts: vec![Part::Text(name.to_owned())],
            receiver: None,
            changes: vec![],
            members: None,
        };
        match (&self.constructors, input) {
            (None, None) if !root.subtree().any(|n| n.kind() == K::MacroType) => {
                header.changes = bound_paths(decl, label, &self.field_paths)?;
                Some(Piece::Fixed(std::rc::Rc::new(header)))
            }
            (Some(path), Some(input)) => {
                let mut ids = path.iter().copied();
                let (spine, hole) = fragments::field_spine(root, |_| ids.next(), w)?;
                if hole.kind() != K::MacroType || ids.next().is_some() {
                    return None;
                }
                header.changes.push(fragments::Change {
                    root,
                    how: Replacement::Type(spine),
                });
                Some(Piece::Selected(std::rc::Rc::new(header), input))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FunctionInput {
    pub target: ItemId,
    pub parameter: usize,
    pub name: Option<usize>,
    pub flag: Option<(usize, bool)>,
}

#[derive(Clone, Copy, Debug)]
pub struct Invocation {
    pub function: Option<FunctionInput>,
    pub entry: ItemId,
    pub subject: Option<ItemId>,
    pub file: FileId,
    pub bound: u32,
    pub choices: Option<u32>,
}

impl Invocation {
    /// Read the validated literal from the written invocation again on
    /// replay. No syntax node or guest value survives across revisions.
    pub fn name_argument(self, world: &World) -> Option<String> {
        let source = world.file(self.file);
        let call = source.parsed.tree.node(self.bound).child(K::BangExpr)?;
        literal(
            call.children()
                .filter(|c| !c.is_token())
                .nth(1 + self.function.and_then(|f| f.name).unwrap_or(0))?,
            &source.text,
        )
    }
}

/// Keep the argument ordinal until the resolver can recover its current span.
#[derive(Debug)]
pub struct Failure {
    pub reason: String,
    pub argument: Option<u32>,
}

/// Selection is per written invocation. An empty result still owns the
/// request. Refusing a request aborts the entire publication.
pub trait Evaluator {
    fn evaluate(&mut self, request: Invocation) -> Result<Vec<NamedDeclaration>, Failure>;
}

fn bound_paths<'a>(
    decl: Node<'a>,
    label: Node<'a>,
    paths: &[(u32, Option<ItemId>)],
) -> Option<Vec<fragments::Change<'a>>> {
    let mut nodes = decl.subtree();
    paths
        .iter()
        .map(|&(path, id)| {
            let root = nodes.find(|n| n.index() == path)?;
            if root.index() <= label.index() {
                return None;
            }
            let how = match (root.kind(), id) {
                (K::PathType, None) => Replacement::Subject,
                (K::Ident, Some(id)) => Replacement::Callee(Def::Item(id)),
                _ => return None,
            };
            Some(fragments::Change { root, how })
        })
        .collect()
}

impl Record {
    fn header<'a>(
        &self,
        w: &'a World,
        name: &str,
        value: Option<u64>,
        lists: Vec<Vec<NamedField>>,
        chosen: Vec<Vec<(Node<'a>, Def)>>,
    ) -> Option<Header<'a>> {
        let file = w.files.get(self.file.0 as usize)?;
        let decl = file.parsed.tree.all().find(|n| n.index() == self.node)?;
        if !matches!(
            (decl.kind(), value),
            (K::StructItem | K::EnumItem, None) | (K::ConstItem, Some(_))
        ) {
            return None;
        }
        let label = decl.child(K::Ident).or_else(|| decl.child(K::Splice))?;
        if label.kind() == K::Ident && label.text(&file.text) != name {
            return None;
        }
        let mut changes = Vec::new();
        if let Some(value) = value {
            let root = decl
                .children()
                .skip_while(|n| n.kind() != K::Eq)
                .find(|n| n.kind() == K::Splice)?;
            changes.push(fragments::Change {
                root,
                how: Replacement::Usize(value),
            });
        }
        changes.extend(bound_paths(decl, label, &self.field_paths)?);
        let members = if lists.is_empty() {
            None
        } else {
            let list = decl
                .child(K::FieldList)
                .or_else(|| decl.child(K::VariantList))?;
            let expected = if list.kind() == K::VariantList {
                K::Variant
            } else {
                K::Field
            };
            let mut slots = lists.into_iter();
            let mut pieces = Vec::new();
            for member in list.children().filter(|n| !n.is_token()) {
                match member.kind() {
                    K::Splice => {
                        for (site, label, input) in slots.next()? {
                            pieces.push(site.selected(w, expected, &label, input)?);
                        }
                    }
                    K::Field | K::Variant => {
                        let field_name = member.child(K::Ident)?;
                        let mut local = Vec::new();
                        while changes
                            .first()
                            .is_some_and(|c| c.root.index() < member.end_index())
                        {
                            local.push(changes.remove(0));
                        }
                        pieces.push(Piece::Fixed(std::rc::Rc::new(Header {
                            text: &file.text,
                            decl: member,
                            name: field_name,
                            parts: vec![Part::Text(field_name.text(&file.text).to_owned())],
                            receiver: None,
                            changes: local,
                            members: None,
                        })));
                    }
                    _ => return None,
                }
            }
            if slots.next().is_some() || !changes.is_empty() {
                return None;
            }
            Some((list, pieces))
        };
        if !chosen.is_empty() {
            let mut prefix = Vec::new();
            let mut selections = chosen.into_iter();
            let mut fixed = self.derives.iter();
            for root in decl.children().filter(|n| n.kind() == K::Bounds) {
                let mut entries = Vec::new();
                for bound in root.children().filter(|n| n.kind() == K::Bound) {
                    let path = one(bound)?;
                    match path.kind() {
                        K::PathType => {
                            let &(at, def) = fixed.next()?;
                            if at != path.index() {
                                return None;
                            }
                            entries.push((bound, def, false));
                        }
                        K::MacroType => entries
                            .extend(selections.next()?.into_iter().map(|(n, d)| (n, d, true))),
                        _ => return None,
                    }
                }
                prefix.push(fragments::Change {
                    root,
                    how: Replacement::Derives(entries),
                });
            }
            if fixed.next().is_some() || selections.next().is_some() {
                return None;
            }
            prefix.append(&mut changes);
            changes = prefix;
        } else if !self.derives.is_empty() {
            let mut prefix = Vec::new();
            let mut nodes = decl.subtree();
            for &(at, def) in &self.derives {
                let root = nodes.find(|n| n.index() == at)?;
                if root.kind() != K::PathType || root.index() >= label.index() {
                    return None;
                }
                prefix.push(fragments::Change {
                    root,
                    how: Replacement::Callee(def),
                });
            }
            prefix.append(&mut changes);
            changes = prefix;
        }
        Some(Header {
            text: &file.text,
            decl,
            name: label,
            parts: vec![Part::Text(name.to_owned())],
            receiver: None,
            changes,
            members,
        })
    }
}

/// A checked implementation attached to an evaluated record. Retain
/// only the invocation and stable output coordinates for the typed pass.
#[derive(Clone, Debug)]
pub struct Attached {
    pub request: Invocation,
    pub position: usize,
    pub name: Arc<str>,
    pub site: Arc<str>,
}

pub(super) fn selected<'a>(
    world: &'a World,
    evaluator: &mut dyn Evaluator,
    request: Invocation,
    bindings: &mut Bindings,
    site: Node<'a>,
    names: &Uses,
    definition: &Uses,
) -> Result<Outputs<'a>, Box<Diagnostic>> {
    let values = evaluator.evaluate(request).map_err(|failure| {
        if let (Some(function), Some(0)) = (request.function, failure.argument)
            && let Some(arg) = site.child(K::BangExpr).and_then(|call| {
                call.children()
                    .filter(|n| !n.is_token())
                    .nth(1 + function.parameter)
            })
        {
            return Diagnostic::new(
                codes::UNRESOLVED,
                failure.reason,
                arg.span(),
                format!("rejected by `{}`", world.item(request.entry).name),
            )
            .also(site.span(), "the macro was invoked here");
        }
        invalid(site.span(), &failure.reason)
    })?;
    let text = &world.file(request.file).text;
    let mut choices = Vec::new();
    if let Some(group) = crate::macro_code::nested_derives(site, text) {
        for bound in group.children().filter(|n| n.kind() == K::Bound) {
            let Some((path, def)) = one(bound)
                .filter(|p| p.kind() == K::PathType)
                .and_then(|p| Some((p, binding(names, p)?)))
            else {
                return Err(invalid(bound.span(), "expected a resolved trait or class").into());
            };
            if !matches!(def, Def::Item(id) if world.item(id).kind==crate::ItemKind::Interface)
                && !matches!(def, Def::Builtin(i) if crate::names::BUILTIN[i as usize].1=="marker")
            {
                return Err(invalid(path.span(), "expected a trait or class").into());
            }
            choices.push((bound, def));
        }
    }
    let mut headers = Vec::new();
    for (position, value) in values.into_iter().enumerate() {
        match value {
            NamedDeclaration::Require(demand) => bindings.demands.push(demand),
            NamedDeclaration::Trait { name, site } => bindings.attached.push(Attached {
                request,
                position,
                name,
                site,
            }),
            header => headers.push(header),
        }
    }
    headers
        .into_iter()
        .map(|output| {
            let (record, name, value, lists, selections) = match output {
                NamedDeclaration::Require(_) | NamedDeclaration::Trait { .. } => {
                    return Err(invalid(site.span(), "expected a declaration header").into());
                }
                NamedDeclaration::Forwarded {
                    file,
                    node,
                    name,
                    constant,
                } => {
                    return fragments::forwarded(
                        world,
                        definition,
                        request.entry,
                        file,
                        node,
                        &name,
                        constant,
                    )
                    .map(std::rc::Rc::new)
                    .ok_or_else(|| {
                        invalid(site.span(), "invalid forwarded function quotation").into()
                    });
                }
                NamedDeclaration::Function(f) => {
                    return f
                        .header(world)
                        .ok_or_else(|| invalid(site.span(), "invalid function quotation").into());
                }
                NamedDeclaration::Value(record) => record,
                NamedDeclaration::Inherent {
                    file,
                    node,
                    receiver,
                    name,
                    methods,
                } => {
                    let source = world.file(file);
                    let decl = source.parsed.tree.node(node);
                    let implementation = || {
                        let label = decl.child(K::MacroType)?;
                        let list = decl.child(K::ItemList)?;
                        let pieces = methods
                            .into_iter()
                            .map(|method| method.header(world).map(Piece::Fixed))
                            .collect::<Option<Vec<_>>>()?;
                        Some(std::rc::Rc::new(Header {
                            text: &source.text,
                            decl,
                            name: label,
                            parts: vec![Part::Text(name.to_string())],
                            receiver: Some(receiver),
                            changes: vec![],
                            members: Some((list, pieces)),
                        }))
                    };
                    return implementation().ok_or_else(|| {
                        invalid(site.span(), "invalid implementation quotation").into()
                    });
                }
            };
            let mut chosen = Vec::new();
            let mut seen = record
                .derives
                .iter()
                .map(|(_, def)| *def)
                .collect::<Vec<_>>();
            for indices in selections {
                let mut list = Vec::new();
                for index in indices {
                    let &(bound, def) = choices
                        .get(index as usize)
                        .ok_or_else(|| invalid(site.span(), "missing chosen derive"))?;
                    if seen.contains(&def) {
                        return Err(Box::new(Diagnostic::new(
                            codes::UNRESOLVED,
                            format!(
                                "{} already derives {} for {}",
                                world.item(request.entry).name,
                                bound.text(text),
                                name
                            ),
                            bound.span(),
                            "duplicate derive entry",
                        )));
                    }
                    seen.push(def);
                    list.push((bound, def));
                }
                chosen.push(list);
            }
            record
                .header(world, &name, value, lists, chosen)
                .map(std::rc::Rc::new)
                .ok_or_else(|| {
                    invalid(site.span(), "invalid record quotation for this revision").into()
                })
        })
        .collect()
}

impl World {
    pub fn record_input(&self, file: FileId, node: u32) -> bool {
        self.record_inputs.contains(&(file, node))
    }
}

fn mark_inputs(world: &mut World, done: usize) {
    for (file, plan) in written::discover(world, done) {
        for entry in plan.entries {
            let node = world.item(entry.id).node;
            let decl = world.file(file).parsed.tree.node(node);
            if matches!(
                entry.result,
                ResultKind::Items | ResultKind::One(K::StructItem | K::EnumItem | K::FnItem)
            ) && parameter(world, &plan.names, decl).is_some()
            {
                // Only a direct quotation can be published without running
                // the computation. Never select a different interpreter
                // because a helper, binding or loop has a familiar shape.
                let direct = decl.child(K::Block).and_then(one).is_some_and(|stmt| {
                    stmt.kind() == K::ExprStmt
                        && stmt.child(K::Semi).is_none()
                        && stmt.child(K::TemplateExpr).is_some()
                });
                // A copied signature is bound to the function input.
                // Report an invalid direct template at its definition.
                if direct
                    && matches!(
                        parameter(world, &plan.names, decl),
                        Some(Input::Function(_))
                    )
                {
                    continue;
                }
                if !direct
                    || definition(
                        world,
                        &plan.names,
                        &world.file(file).text,
                        decl,
                        entry.result,
                        entry.fallible,
                    )
                    .is_none()
                {
                    world.record_inputs.insert((file, node));
                }
            }
        }
    }
}

/// The two passes always share the same input trees, package identities
/// and numbering. Only the final pass may install generated names.
pub struct Stage<'a> {
    std: &'a crate::StdPrefix,
    threads: usize,
    original: World,
    written: crate::Resolved,
}

impl<'a> Stage<'a> {
    pub fn organized(
        std: &'a crate::StdPrefix,
        inputs: &crate::Inputs,
        threads: usize,
    ) -> Option<Self> {
        if !inputs.files.iter().any(|file| {
            file.parsed
                .tree
                .root()
                .children()
                .any(|n| n.kind() == K::MacroItem && candidate(n, &file.text))
        }) {
            return None;
        }
        let (sources, parsed, modules, edges) = inputs.clone().into_parts();
        let mut world = std.resolved.world.clone();
        world.extend(sources, parsed, modules);
        world.set_crate_edges(edges);
        Self::new(std, world, threads)
    }

    fn new(std: &'a crate::StdPrefix, mut world: World, threads: usize) -> Option<Self> {
        let done = std.resolved.world.files.len();
        if !world.module_macros {
            return None;
        }
        let imports = world.imports.clone();
        if !world.organized_modules.is_empty() {
            world.imports = imports.clone().extend(&world, done).0;
        }
        mark_inputs(&mut world, done);
        if world.record_inputs.is_empty() {
            return None;
        }
        world.imports = imports;
        let original = world.clone();
        world.module_macros = false;
        let written = crate::resolve_world(world, threads, Some(&std.resolved), None);
        Some(Self {
            std,
            threads,
            original,
            written,
        })
    }

    /// A callback may need lowering before the evaluator can publish
    /// any declarations. Only use this snapshot to infer its signature.
    pub fn into_written(self) -> crate::Resolved {
        self.written
    }

    pub fn written(&self) -> &crate::Resolved {
        &self.written
    }

    /// Check the authority of a function handle before evaluating the body.
    /// These errors belong to the definition even if there is no invocation.
    pub fn function_diagnostic(&self) -> Option<Box<(u32, Diagnostic)>> {
        self.original
            .record_inputs
            .iter()
            .filter_map(|&(file, node)| {
                let source = self.original.file(file);
                let uses = &self.written.files[file.0 as usize].uses;
                let decl = source.parsed.tree.node(node);
                let d =
                    functions::definition_error(&self.original, uses, &source.text, decl, true)?;
                Some((file.0, d))
            })
            .min_by_key(|(file, d)| (*file, d.primary.span.start))
            .map(Box::new)
    }

    pub fn publish(&self, evaluator: &mut dyn Evaluator) -> crate::Resolved {
        crate::resolve_using(
            self.original.clone(),
            self.threads,
            Some(&self.std.resolved),
            None,
            Some(evaluator),
        )
    }

    /// A failed written-only pass can still explain a reference to a
    /// pending declaration. Never install these names or retry lookup
    /// with them in scope. Only refine unresolved, unqualified type uses
    /// in producers, in the same file as the request.
    fn explain_pending(&mut self) -> bool {
        let world = &self.written.world;
        let mut explained = false;
        for (file, plan) in written::discover(world, self.std.resolved.world.files.len()) {
            let f = world.file(file);
            let tree = &f.parsed.tree;
            let mut outputs = FastSet::default();
            let mut headers = FastMap::default();
            for entry in &plan.entries {
                if !entry.fallible
                    && let Some(def) = fragments::pending(
                        world,
                        &plan.names,
                        &f.text,
                        tree.node(world.item(entry.id).node),
                        entry.result,
                    )
                {
                    headers.insert(entry.id, def);
                }
            }
            for req in &plan.requests {
                let (Some(id), Some(subject)) = (req.entry, req.subject) else {
                    continue;
                };
                let Some(def) = headers.get(&id) else {
                    continue;
                };
                let node = tree.node(world.item(subject).node);
                let Some(arg) = def.argument(&f.text, tree.node(req.site), Some(node)) else {
                    continue;
                };
                let site = Site {
                    start: tree.node(req.site).span().start,
                    subject_id: Some(subject),
                    arg: &arg,
                    target: None,
                    text: &f.text,
                    uses: &plan.names,
                    subject: Some(node),
                };
                for header in &def.outputs {
                    if matches!(header.decl.kind(), K::StructItem | K::EnumItem)
                        && let Some(name) = header.spelling(&site, None)
                    {
                        outputs.insert(name);
                    }
                }
            }
            if outputs.is_empty() {
                continue;
            }
            let names = &mut self.written.files[file.0 as usize];
            for entry in &plan.entries {
                let item = world.item(entry.id);
                if !world.record_input(file, item.node) {
                    continue;
                }
                let Some(block) = tree.node(item.node).child(K::Block) else {
                    continue;
                };
                for path in block.subtree().filter(|n| n.kind() == K::PathType) {
                    let Some(token) = one(path).and_then(|seg| seg.child(K::Ident)) else {
                        continue;
                    };
                    let name = token.text(&f.text);
                    if !outputs.contains(name)
                        || !matches!(names.uses.def(token.index()), Some(Def::Unresolved))
                    {
                        continue;
                    }
                    if let Some(d) = names
                        .diags
                        .iter_mut()
                        .find(|d| d.code == codes::UNRESOLVED && d.primary.span == token.span())
                    {
                        *d = Diagnostic::new(
                            codes::UNRESOLVED,
                            format!("{} names {name}, which a macro generates", item.name),
                            token.span(),
                            "this declaration is unavailable while computing code",
                        )
                        .help("use a written type in the producer");
                        explained = true;
                    }
                }
            }
        }
        explained
    }

    pub fn reject(
        mut self,
        reason: String,
        source: Option<Box<(u32, Diagnostic)>>,
    ) -> crate::Resolved {
        if source.is_none() && self.explain_pending() {
            return self.written;
        }
        let (file, diagnostic) = source.map(|p| *p).unwrap_or_else(|| {
            let &(file, at) = self
                .original
                .record_inputs
                .iter()
                .min_by_key(|(f, n)| (f.0, *n))
                .unwrap();
            (
                file.0,
                invalid(
                    self.original.file(file).parsed.tree.node(at).span(),
                    &reason,
                ),
            )
        });
        self.written.files[file as usize].diags.push(diagnostic);
        self.written
    }
}
