//! Lower runtime instances against a sealed revision. The publisher
//! assigns dense IDs in discovery order and immediately queues new
//! callees and table entries. No worker waits on another instance.
//! This preserves the breadth-first IDs of the serial collector.

use proverb_core::chapter13::{self as c, Ty};
use proverb_core::intern::FxMap;

use super::body::{LocalSlots, Lowered, lower, thunk_abi};
use super::data::{self, Recipe};
use super::ty::RTy;
use super::{
    Compile, Cx, Instance, InstanceKey, Specialization, Table, runtime_members, trait_decl,
    unsupported,
};
use crate::Result;
use crate::ir::*;

pub(super) fn shard(inst: &Instance) -> u8 {
    use std::hash::{Hash, Hasher};
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    inst.key.hash(&mut hash);
    hash.finish() as u8
}

pub(super) fn lower_one(cx: &Cx<'_>, policy: Specialization, inst: &Instance) -> Result<Lowered> {
    let shared = !inst.types.is_empty()
        && matches!(inst.key, InstanceKey::Function { .. })
        && policy.compile(cx, inst) == Compile::Shared;
    let mut item = lower(cx, inst, shared).map_err(|mut e| {
        e.function = Some(inst.name.clone());
        e
    })?;
    if !matches!(&inst.key, InstanceKey::Function { arguments, .. } if arguments.is_empty()) {
        item.slots.generated_symbol = Some(inst.key.symbol());
    }
    Ok(item)
}

pub(crate) fn link(
    cx: &Cx<'_>,
    policy: Specialization,
    threads: usize,
    foreign: Option<&super::Foreign>,
) -> Result<Program> {
    link_with(
        cx,
        Roots::All(foreign),
        threads.into(),
        |inst| lower_one(cx, policy, &inst).map(Lowered::into_parts),
        |slots| slots,
        |_, _, _| {},
    )
    .map(|(program, _)| program)
}

#[derive(Clone, Copy)]
pub(super) enum Roots<'a> {
    All(Option<&'a super::Foreign>),
    Selected(&'a [Instance]),
}

enum DataSlot {
    Source(usize),
    Table(Recipe),
}

/// Workers copy the likely result. A changed mapping falls back to the
/// retained local instructions before publishing anything to the new image.
pub(super) enum Candidate<'a> {
    Local(Function),
    Linked {
        function: Function,
        local: &'a Function,
        slots: &'a Relocations,
        globals: &'a [Type],
    },
}

impl From<Function> for Candidate<'_> {
    fn from(function: Function) -> Self {
        Self::Local(function)
    }
}

/// The collector determines discovery, relocation and diagnostic order.
/// One-shot producers move their function and slots here. Live producers
/// copy the function on a worker and lend the slots from the retained entry.
pub(super) fn link_with<'a, M: Send, F: Send + Into<Candidate<'a>>>(
    cx: &Cx<'_>,
    roots: Roots<'_>,
    plan: c::check::BodySchedule<'_>,
    produce: impl Fn(Instance) -> Result<(F, M)> + Sync,
    slots_of: impl Fn(&M) -> &LocalSlots,
    mut retain: impl FnMut(M, Relocations, bool),
) -> Result<(Program, Discovery)> {
    let mut instances: Vec<Instance> = vec![];
    let mut ids: FxMap<InstanceKey, usize> = FxMap::default();
    if let Roots::Selected(selected) = roots {
        for root in selected {
            if let std::collections::hash_map::Entry::Vacant(slot) = ids.entry(root.key.clone()) {
                slot.insert(instances.len());
                instances.push(root.clone());
            }
        }
    } else {
        for (name, sig) in &cx.p.fns {
            let Some(instance) = Instance::root(name, sig) else {
                continue;
            };
            if ids.insert(instance.key.clone(), instances.len()).is_some() {
                return Err(unsupported("two functions of one name"));
            }
            instances.push(instance);
            if cx.body(name).is_some() && super::body::result::converts(cx, sig)? {
                let called = super::body::result::instance(name, vec![], vec![], vec![]);
                ids.insert(called.key.clone(), instances.len());
                instances.push(called);
            }
        }
    }
    let mut types = Types::new(cx);
    // Preserve diagnostic precedence. Discovery failures precede any
    // relocation failure, even as we overlap the two.
    let mut link_error = None;
    // Batch linking reserves all source statics in declaration order.
    // A rooted request shares one dense space for reachable definitions,
    // including tables, without gaps for unreferenced source statics.
    let mut data = match roots {
        Roots::All(_) => (0..cx.statics.len()).map(DataSlot::Source).collect(),
        Roots::Selected(_) => Vec::new(),
    };
    let mut sources = FxMap::default();
    // Compare complete bounds within a receiver/trait bucket. Printed names
    // omit logical indices and are not evidence of equal declarations.
    type TableSlots = FxMap<(RTy, Option<String>), Vec<(Table, usize)>>;
    let mut tables = TableSlots::default();
    plan.schedule.discover(
        instances.into_iter(),
        shard,
        |inst| inst.key.scheduling_key(plan),
        produce,
        |_, result, instances| {
            let (function, metadata) = result?;
            let l = slots_of(&metadata);
            // Only earlier publications can own fixed slots for this body.
            // Count before registering calls and witness-table methods.
            let function_prefix = ids.len();
            let mut register = |inst: &Instance| {
                *ids.entry(inst.key.clone())
                    .or_insert_with(|| instances.push(inst.clone()))
            };
            let map: Vec<_> = l.callees.iter().map(&mut register).collect();
            let mut table_map = Vec::with_capacity(l.tables.len());
            for (table, t, evidence) in &l.tables {
                let rt = cx.rty(t)?;
                let family = match table {
                    Table::Record => None,
                    Table::Members(b) => Some(b.r#trait.clone()),
                };
                let bucket = tables.entry((rt.clone(), family)).or_default();
                let slot = if let Some((_, slot)) = bucket.iter().find(|(b, _)| b == table) {
                    *slot
                } else {
                    let key = match table {
                        Table::Record => super::DataKey::Record(rt.clone()),
                        Table::Members(b) => super::DataKey::members(cx.st, rt.clone(), b)?,
                    };
                    types
                        .program
                        .generated_data
                        .insert(data.len(), key.symbol());
                    let mut recipe = data::table(cx, table, t, evidence, rt)?;
                    for word in &mut recipe.item.init {
                        if let Operand::Function(i) = word {
                            *i = register(&recipe.imports[*i]);
                        }
                    }
                    recipe.imports = Vec::new();
                    let slot = data.len();
                    bucket.push((table.clone(), slot));
                    data.push(DataSlot::Table(recipe));
                    slot
                };
                table_map.push(slot);
            }
            if link_error.is_none() {
                if let Some(symbol) = l.generated_symbol {
                    types
                        .program
                        .generated_symbols
                        .insert(types.program.functions.len(), symbol);
                }
                let source_slot = |id| match roots {
                    Roots::All(_) => id,
                    Roots::Selected(_) => *sources.entry(id).or_insert_with(|| {
                        let slot = data.len();
                        data.push(DataSlot::Source(id));
                        slot
                    }),
                };
                match types.function(
                    function.into(),
                    l,
                    function_prefix,
                    map,
                    &table_map,
                    source_slot,
                ) {
                    Ok((f, slots, reused)) => {
                        retain(metadata, slots, reused);
                        types.program.functions.push(f);
                    }
                    Err(e) => link_error = Some(e),
                }
            }
            Ok(())
        },
    )?;
    if let Some(e) = link_error {
        return Err(e);
    }
    for slot in data {
        let recipe = match slot {
            DataSlot::Table(recipe) => recipe,
            DataSlot::Source(i) => data::source(cx, &cx.statics[i])?,
        };
        let mut item = recipe.item;
        item.ty = types.runtime(&recipe.types[item.ty.0])?;
        for word in &mut item.init {
            if let Operand::SizeOf(t) | Operand::AlignOf(t) | Operand::IsPointer(t) = word {
                *t = types.runtime(&recipe.types[t.0])?;
            }
        }
        types.program.statics.push(item);
    }
    for (key, &id) in &ids {
        let f = &types.program.functions[id];
        if let InstanceKey::Function { name, .. } = key
            && f.body.is_none()
            && f.linkage == crate::Linkage::C
            && f.name != *name
        {
            types.program.imported_instances.insert(id, name.clone());
        }
    }
    if let Roots::All(Some(foreign)) = roots {
        types.publish(foreign)?;
    }
    Ok((
        types.program,
        Discovery {
            types: types.ids,
            functions: ids,
        },
    ))
}

/// The program's types, interned in the order they are first met.
struct Types<'a, 'p> {
    cx: &'a Cx<'p>,
    program: Program,
    ids: FxMap<RTy, TypeId>,
    nodes: FxMap<Type, TypeId>,
}

/// A core type for a runtime type: what is needed to lay it out.
pub(crate) fn runtime_type(t: &RTy) -> Ty {
    let all = |ts: &[RTy]| ts.iter().map(runtime_type).collect();
    match t {
        RTy::Int { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: false,
        },
        RTy::Size { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: true,
        },
        RTy::Bool => Ty::Bool,
        RTy::Char => Ty::Char,
        RTy::Float(w) => Ty::Float { width: *w },
        RTy::Ptr(t) => Ty::Ptr {
            target: Box::new(runtime_type(t)),
        },
        RTy::Array(t, n) => Ty::Array {
            elem: Box::new(runtime_type(t)),
            len: c::Len::Lit { n: *n },
        },
        RTy::Slice(t) => Ty::Slice {
            elem: Box::new(runtime_type(t)),
        },
        RTy::Str => Ty::Str,
        RTy::Tuple(ts) => Ty::tuple(all(ts)),
        RTy::Package(payload, groups) => Ty::Any {
            binders: groups
                .iter()
                .map(|group| (group.iter().map(|i| (i.clone(), vec![])).collect(), false))
                .collect(),
            logicals: vec![],
            body: Box::new(runtime_type(payload)),
        },
        RTy::Named { name, args } => Ty::Named {
            name: name.clone(),
            args: all(args),
            indices: vec![],
            evidence: Default::default(),
        },
        RTy::FnPtr(ps, r) | RTy::ExternFn(ps, r) => {
            let modes = ps.iter().map(|p| match p.0 {
                Mode::Value => c::Mode::Val,
                Mode::Shared => c::Mode::Shr,
                Mode::Mutable => c::Mode::Mut,
            });
            let modes = modes.collect();
            let params = ps.iter().map(|p| runtime_type(&p.1)).collect();
            let ret = Box::new(runtime_type(r));
            match t {
                RTy::ExternFn(..) => Ty::ExternFn { modes, params, ret },
                _ => Ty::FnPtr { modes, params, ret },
            }
        }
        RTy::Never => Ty::Never,
        RTy::Const(n) => Ty::Const {
            arg: c::Len::Lit { n: *n },
        },
        RTy::Erased => Ty::Logical {
            ty: c::LogicalTy::None,
        },
        RTy::Table(_) | RTy::Record(_) | RTy::CResult(_) | RTy::CPayload(_) => {
            unreachable!("no type argument is a type that only erasure makes")
        }
    }
}

impl<'a, 'p> Types<'a, 'p> {
    fn new(cx: &'a Cx<'p>) -> Self {
        let mut t = Types {
            cx,
            program: Program {
                target: Some(cx.target),
                ..Program::default()
            },
            ids: FxMap::default(),
            nodes: FxMap::default(),
        };
        // The scalar types every backend may name, in a fixed order.
        t.node(Type::U32);
        t.node(Type::Bool);
        t.node(Type::Unit);
        t.node(Type::Char);
        for bits in [8, 16, 32, 64] {
            for signed in [false, true] {
                if bits != 32 || signed {
                    t.node(Type::Integer { bits, signed });
                }
            }
        }
        t
    }

    fn node(&mut self, ty: Type) -> TypeId {
        if let Some(id) = self.nodes.get(&ty) {
            return *id;
        }
        let id = TypeId(self.program.types.len());
        self.program.types.push(ty.clone());
        self.nodes.insert(ty, id);
        id
    }

    fn publish(&mut self, foreign: &super::Foreign) -> Result<()> {
        let mut found = 0;
        for f in &mut self.program.functions {
            let source = f.name.strip_suffix(super::C_RESULT).unwrap_or(&f.name);
            if f.linkage == crate::Linkage::C
                && let Some(name) = foreign.functions.get(source)
            {
                f.linkage = crate::Linkage::Export(name.clone());
                found += 1;
            }
        }
        if found != foreign.functions.len() {
            return Err(unsupported(
                "an exported function without a runtime definition of C calling convention",
            ));
        }
        self.program.header = foreign.header.clone();
        for (name, export) in &foreign.structs {
            // Publication chooses the external name, never the layout.
            // Core files may supply this map independently of the source.
            let tagged = self.cx.enums.get(name.as_str());
            if !tagged.is_some_and(|e| e.tag.is_some())
                && !self
                    .cx
                    .structs
                    .get(name.as_str())
                    .is_some_and(|s| s.c_abi && s.type_params.is_empty() && s.indices.is_empty())
            {
                return Err(unsupported(
                    "an exported layout without an extern declaration of its type",
                ));
            }
            let id = self.runtime(&RTy::Named {
                name: name.clone(),
                args: vec![],
            })?;
            let linkage = match self.program.types[id.0] {
                Type::Struct(s) => &mut self.program.structs[s].linkage,
                Type::Enum(e) => &mut self.program.enums[e].linkage,
                _ => return Err(unsupported("an extern layout without a runtime type")),
            };
            *linkage = export
                .clone()
                .map_or(crate::Linkage::C, crate::Linkage::Export);
        }
        for (name, ty) in &foreign.aliases {
            let id = self.runtime(&self.cx.rty(ty)?)?;
            self.program.type_exports.push((name.clone(), Some(id)));
        }
        Ok(())
    }

    fn runtime(&mut self, t: &RTy) -> Result<TypeId> {
        self.id(t)?
            .ok_or_else(|| unsupported("a logical type where a value is needed"))
    }

    /// Numbered fields in layout order for tuples and trait values.
    fn aggregate(&mut self, t: &RTy, parts: &[RTy]) -> Result<Option<TypeId>> {
        let s = self.program.structs.len();
        let id = self.reserve(t, Type::Struct(s));
        self.program.structs.push(Struct {
            name: t.to_string(),
            linkage: crate::Linkage::Internal,
            copy: false,
            discard: false,
            has_erased_fields: false,
            foreign: false,
            fields: vec![],
            align: None,
            shared_writes: false,
        });
        let mut fields = vec![];
        for (i, e) in parts.iter().enumerate() {
            if let Some(ty) = self.id(e)? {
                fields.push(Field {
                    name: i.to_string(),
                    ty,
                });
            }
        }
        let d = &mut self.program.structs[s];
        d.has_erased_fields = fields.len() != parts.len();
        d.fields = fields;
        Ok(Some(id))
    }

    /// The IR type of a runtime type; none for a logical one.
    fn id(&mut self, t: &RTy) -> Result<Option<TypeId>> {
        if let Some(id) = self.ids.get(t) {
            return Ok(Some(*id));
        }
        let node = match t {
            RTy::Erased => return Ok(None),
            RTy::Size { bits, signed } => {
                return self.id(&RTy::Int {
                    bits: *bits,
                    signed: *signed,
                });
            }
            RTy::Int {
                bits: 32,
                signed: false,
            } => Type::U32,
            RTy::Int { bits, signed } => Type::Integer {
                bits: *bits,
                signed: *signed,
            },
            RTy::Bool => Type::Bool,
            RTy::Char => Type::Char,
            RTy::Float(w) => Type::Float(*w),
            RTy::Never => Type::Unit,
            RTy::ExternFn(..) => Type::ForeignFn,
            RTy::Const(_) => return Err(unsupported("a const argument where a type is needed")),
            RTy::Tuple(ts) if ts.is_empty() => Type::Unit,
            RTy::Ptr(e) => Type::Pointer(self.runtime(e)?),
            RTy::Array(e, n) => Type::Array(self.runtime(e)?, *n),
            RTy::Slice(e) => Type::Slice(self.runtime(e)?),
            RTy::Str => Type::Slice(self.node(Type::Integer {
                bits: 8,
                signed: false,
            })),
            RTy::FnPtr(ps, r) => {
                let mut params = vec![];
                for (m, p) in ps {
                    match (m, p) {
                        (Mode::Value, p) => {
                            if let Some(id) = self.id(p)? {
                                params.push((Mode::Value, id));
                            }
                        }
                        (m, RTy::Tuple(es)) => {
                            // Match Fx::param for indirect calls too. A unit
                            // inside a tuple is itself a component.
                            let mut pending: Vec<_> = es.iter().rev().collect();
                            while let Some(e) = pending.pop() {
                                if *m == Mode::Shared
                                    && let RTy::Tuple(children) = e
                                    && !children.is_empty()
                                {
                                    pending.extend(children.iter().rev());
                                    continue;
                                }
                                if let Some(id) = self.id(e)? {
                                    params.push((*m, id));
                                }
                            }
                        }
                        (m, p) => {
                            if let Some(id) = self.id(p)? {
                                params.push((*m, id));
                            }
                        }
                    }
                }
                let ret = match self.id(r)? {
                    Some(id) => id,
                    None => self.node(Type::Unit),
                };
                Type::FnPtr(params, ret)
            }
            RTy::Tuple(ts) => return self.aggregate(t, ts),
            RTy::Package(payload, groups) => {
                let mut parts = vec![payload.as_ref().clone()];
                for group in groups {
                    parts.push(super::body::byte_ptr());
                    parts.extend(
                        group
                            .iter()
                            .map(|i| RTy::Ptr(Box::new(RTy::Table(i.clone())))),
                    );
                }
                return self.aggregate(t, &parts);
            }
            RTy::Record(n) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.program.structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    foreign: false,
                    fields: vec![],
                    align: None,
                    shared_writes: false,
                });
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::FnPtr(
                    vec![
                        (crate::Mode::Value, bp.clone()),
                        (crate::Mode::Value, bp.clone()),
                    ],
                    Box::new(RTy::unit()),
                ))?;
                let mut fields = vec![
                    Field {
                        name: "size".into(),
                        ty: word,
                    },
                    Field {
                        name: "align".into(),
                        ty: word,
                    },
                    Field {
                        name: "drop".into(),
                        ty: drop,
                    },
                    Field {
                        name: "pointer".into(),
                        ty: self.runtime(&RTy::Bool)?,
                    },
                ];
                if *n > 0 {
                    fields.push(Field {
                        name: "args".into(),
                        ty: self.runtime(&RTy::Array(Box::new(bp), *n as u64))?,
                    });
                }
                self.program.structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTy::CResult(of) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.program.structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::C,
                    copy: false,
                    discard: false,
                    has_erased_fields: false,
                    foreign: false,
                    shared_writes: false,
                    fields: vec![],
                    align: None,
                });
                let mut fields = vec![Field {
                    name: "tag".into(),
                    ty: self.runtime(&super::body::result::TAG)?,
                }];
                if !super::body::result::payloads(self.cx, of)?.is_empty() {
                    fields.push(Field {
                        name: "payload".into(),
                        ty: self.runtime(&RTy::CPayload(of.clone()))?,
                    });
                }
                self.program.structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTy::CPayload(of) => {
                let e = self.program.enums.len();
                let id = self.reserve(t, Type::Enum(e));
                self.program.enums.push(Enum {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    variants: vec![],
                    untagged: true,
                    tag: None,
                });
                let mut variants = vec![];
                for (name, held) in super::body::result::payloads(self.cx, of)? {
                    let ty = self.runtime(&super::body::result::seen(self.cx, held)?)?;
                    variants.push(Variant {
                        name,
                        fields: vec![ty],
                    });
                }
                self.program.enums[e].variants = variants;
                return Ok(Some(id));
            }
            RTy::Table(r#trait) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.program.structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    foreign: false,
                    fields: vec![],
                    align: None,
                    shared_writes: false,
                });
                let mut fields = vec![];
                for (i, (_, sig)) in runtime_members(self.cx, r#trait)?.into_iter().enumerate() {
                    let ty = self.runtime(&thunk_abi(self.cx, sig)?)?;
                    fields.push(Field {
                        name: i.to_string(),
                        ty,
                    });
                }
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::FnPtr(
                    vec![(crate::Mode::Value, bp.clone()), (crate::Mode::Value, bp)],
                    Box::new(RTy::unit()),
                ))?;
                for a in &trait_decl(self.cx, r#trait)?.assocs {
                    let record = [
                        ("size", word),
                        ("align", word),
                        ("drop", drop),
                        ("pointer", self.runtime(&RTy::Bool)?),
                    ];
                    for (w, ty) in record {
                        fields.push(Field {
                            name: format!("{a}.{w}"),
                            ty,
                        });
                    }
                }
                self.program.structs[s].fields = fields;
                return Ok(Some(id));
            }
            // the pointer is all of the struct that runs, and foreign code
            // sees no more (`foreign.own.cross`)
            RTy::Named { name, args }
                if let [object] = &args[..]
                    && let Some(decl) = self.cx.structs.get(name.as_str())
                    && decl.owns_foreign() =>
            {
                Type::Pointer(self.runtime(object)?)
            }
            RTy::Named { name, .. } => {
                let ty = runtime_type(t);
                if let Ty::Named { args, .. } = &ty
                    && too_large(args)
                {
                    return Err(ever_larger(format!("{name} is used at ever larger types")));
                }
                if let Some(decl) = self.cx.structs.get(name.as_str()) {
                    let foreign = decl.foreign;
                    let s = self.program.structs.len();
                    let id = self.reserve(t, Type::Struct(s));
                    self.program.structs.push(Struct {
                        name: t.to_string(),
                        // A checked C layout survives direct Core erasure.
                        // Publication may additionally give it an export name.
                        linkage: if decl.c_abi {
                            crate::Linkage::C
                        } else {
                            crate::Linkage::Internal
                        },
                        copy: decl.copy,
                        discard: decl.plain,
                        has_erased_fields: false,
                        foreign,
                        fields: vec![],
                        align: self.cx.declared_align(&ty),
                        shared_writes: self.cx.static_mut_of(&ty).is_some(),
                    });
                    if foreign {
                        let byte = self.id(&RTy::Int {
                            bits: 8,
                            signed: false,
                        })?;
                        self.program.structs[s].fields = byte
                            .map(|ty| Field {
                                name: "byte".into(),
                                ty,
                            })
                            .into_iter()
                            .collect();
                        return Ok(Some(id));
                    }
                    let decl_fields = self.cx.struct_fields(&ty)?;
                    let mut fields = vec![];
                    for (f, ft) in &decl_fields {
                        let rt = self.cx.rty(ft)?;
                        if let Some(ty) = self.id(&rt)? {
                            fields.push(Field {
                                name: f.clone(),
                                ty,
                            });
                        }
                    }
                    let d = &mut self.program.structs[s];
                    d.has_erased_fields = fields.len() != decl_fields.len();
                    d.fields = fields;
                    return Ok(Some(id));
                }
                let e = self.program.enums.len();
                let id = self.reserve(t, Type::Enum(e));
                let decl = self.cx.enums.get(name.as_str());
                let tag = decl.and_then(|d| d.tag.as_ref());
                self.program.enums.push(Enum {
                    name: t.to_string(),
                    linkage: match tag {
                        Some(_) => crate::Linkage::C,
                        None => crate::Linkage::Internal,
                    },
                    variants: vec![],
                    untagged: decl.is_some_and(|d| d.union),
                    tag: None,
                });
                if let Some(tag) = tag {
                    let tag = self.runtime(&self.cx.rty(tag)?)?;
                    self.program.enums[e].tag = Some(tag);
                }
                let mut variants = vec![];
                for (v, payload) in self.cx.enum_variants(&ty)? {
                    let mut fields = vec![];
                    for ft in &payload {
                        let rt = self.cx.rty(ft)?;
                        fields.extend(self.id(&rt)?);
                    }
                    variants.push(Variant { name: v, fields });
                }
                self.program.enums[e].variants = variants;
                return Ok(Some(id));
            }
        };
        let id = self.node(node);
        self.ids.insert(t.clone(), id);
        Ok(Some(id))
    }

    /// Give a struct or enum its type before its fields, which may point
    /// back to it.
    fn reserve(&mut self, t: &RTy, node: Type) -> TypeId {
        let id = self.node(node);
        self.ids.insert(t.clone(), id);
        id
    }

    fn function(
        &mut self,
        function: Candidate<'_>,
        l: &LocalSlots,
        function_prefix: usize,
        callees: Vec<usize>,
        tables: &[usize],
        mut source_slot: impl FnMut(usize) -> usize,
    ) -> Result<(Function, Relocations, bool)> {
        use super::body::Data;
        let data: Vec<_> = l
            .data
            .iter()
            .map(|item| match item {
                Data::Static(name) => source_slot(self.cx.static_ids[name.as_str()]),
                Data::Table(k) => tables[*k],
            })
            .collect();
        let type_prefix = self.program.types.len();
        let mut types = vec![];
        for t in &l.types {
            types.push(self.id(t)?);
        }
        let slots = Relocations {
            function_prefix,
            type_prefix,
            types,
            callees,
            data,
        };
        let local = match function {
            Candidate::Local(f) => f,
            Candidate::Linked {
                function,
                local,
                slots: old,
                globals,
            } => {
                if slots.same_mapping(old, &self.program.types, globals) {
                    return Ok((function, slots, true));
                }
                local.clone()
            }
        };
        Ok((slots.apply(&self.program.types, local)?, slots, false))
    }
}

/// Reuse the collector's own indices. A key in the final image can
/// still be new at an earlier point in discovery.
#[derive(Default)]
pub(super) struct Discovery {
    types: FxMap<RTy, TypeId>,
    pub(super) functions: FxMap<InstanceKey, usize>,
}

impl Discovery {
    fn prior(&self, ty: &RTy, prefix: usize) -> Option<TypeId> {
        self.types.get(ty).copied().filter(|id| id.0 < prefix)
    }
}

/// Dense indices assigned to a local body's ordered imports. Valid only
/// while the entire discovery order and type environment are unchanged.
#[derive(Clone)]
pub(super) struct Relocations {
    function_prefix: usize,
    type_prefix: usize,
    types: Vec<Option<TypeId>>,
    callees: Vec<usize>,
    data: Vec<usize>,
}

/// A local import can change freely when its global slot was fixed
/// before visiting this function. Preserve the order and multiplicity of
/// every other import so batch discovery would produce identical slots.
fn remap<T: Eq, I: Copy>(
    slots: &mut Vec<I>,
    old: &[T],
    new: &[T],
    fixed: impl Fn(&T) -> Option<I>,
) -> bool {
    if old == new {
        return true;
    }
    let mut discovered = old
        .iter()
        .zip(slots.iter())
        .filter(|(t, _)| fixed(t).is_none());
    let mut ids = Vec::with_capacity(new.len());
    for t in new {
        if let Some(id) = fixed(t) {
            ids.push(id);
        } else if let Some((prev, &id)) = discovered.next()
            && prev == t
        {
            ids.push(id);
        } else {
            return false;
        }
    }
    if discovered.next().is_some() {
        return false;
    }
    *slots = ids;
    true
}

impl Relocations {
    // These are all inputs to apply besides the local instructions.
    // Aggregate constructors read a second index through the type table.
    // The discovery prefixes belong to the new link and are never reused.
    fn same_mapping(&self, old: &Self, globals: &[Type], previous: &[Type]) -> bool {
        self.callees == old.callees
            && self.data == old.data
            && self.types == old.types
            && self
                .types
                .iter()
                .flatten()
                .all(|id| globals[id.0] == previous[id.0])
    }

    /// Batch discovery reserves every source static and root. Previously
    /// discovered callees are fixed too. A key suffices for those references
    /// because register ignores subsequent requests for the same key.
    /// First discoveries must still match the entire instance input.
    pub(super) fn retarget(
        &mut self,
        old: &LocalSlots,
        new: &LocalSlots,
        index: &Discovery,
        cx: &Cx<'_>,
    ) -> bool {
        let LocalSlots {
            generated_symbol,
            types,
            tables,
            data,
            callees,
        } = old;
        if *generated_symbol != new.generated_symbol || *tables != new.tables {
            return false;
        }
        let functions = self.function_prefix;
        let fixed = |instance: &Instance| {
            index
                .functions
                .get(&instance.key)
                .copied()
                .filter(|&id| id < functions)
        };
        let static_slot = |item: &super::body::Data| match item {
            super::body::Data::Static(name) => cx.static_ids.get(name.as_str()).copied(),
            super::body::Data::Table(_) => None,
        };
        let prefix = self.type_prefix;
        remap(&mut self.types, types, &new.types, |ty| {
            index.prior(ty, prefix).map(Some)
        }) && remap(&mut self.callees, callees, &new.callees, fixed)
            && remap(&mut self.data, data, &new.data, static_slot)
    }

    pub(super) fn apply(&self, globals: &[Type], mut f: Function) -> Result<Function> {
        let ty = |id: TypeId| -> Result<TypeId> {
            self.types[id.0].ok_or_else(|| unsupported("a logical type where a value is needed"))
        };
        f.result = ty(f.result)?;
        for local in &mut f.locals {
            local.ty = ty(local.ty)?;
        }
        for stmt in &mut f.statements {
            stmt.try_for_each_global_mut(|reference| -> Result<()> {
                match reference {
                    GlobalRef::Function(i) | GlobalRef::ForeignFn(i) => *i = self.callees[*i],
                    GlobalRef::Static(i) => *i = self.data[*i],
                    GlobalRef::Type(t) => *t = ty(*t)?,
                    GlobalRef::Struct(i) => {
                        let Type::Struct(index) = globals[ty(TypeId(*i))?.0] else {
                            return Err(unsupported(
                                "a struct value of a type that is not a struct",
                            ));
                        };
                        *i = index;
                    }
                    GlobalRef::Enum(i) => {
                        let Type::Enum(index) = globals[ty(TypeId(*i))?.0] else {
                            return Err(unsupported("a variant of a type that is not an enum"));
                        };
                        *i = index;
                    }
                }
                Ok(())
            })?;
        }
        Ok(f)
    }
}

pub(crate) fn mode(m: c::Mode) -> Mode {
    match m {
        c::Mode::Val => Mode::Value,
        c::Mode::Shr => Mode::Shared,
        c::Mode::Mut => Mode::Mutable,
    }
}

/// The deepest type argument that a declared type may take, and the most
/// types one may be made of. A struct that holds itself at ever larger types
/// has no end. The type checker rejects it (`gen.recursion`), but Core does
/// not, so erasure stops here. The depth alone is no bound: `(T, T)` doubles
/// a type and nests it only once more.
const ARGUMENT_DEPTH: usize = 128;
const ARGUMENT_SIZE: usize = 1 << 16;

/// Whether a type argument is over either limit. It visits no more types
/// than the limits allow.
pub(super) fn too_large(args: &[Ty]) -> bool {
    /// Whether `t` is within `depth`, taking the types it is made of from
    /// `size`.
    fn fits(t: &Ty, depth: usize, size: &mut usize) -> bool {
        if depth == 0 || *size == 0 {
            return false;
        }
        *size -= 1;
        let mut part = |t: &Ty| fits(t, depth - 1, size);
        match t {
            Ty::Ptr { target } => part(target),
            Ty::Any { body, .. } => part(body),
            Ty::Array { elem, .. } | Ty::Slice { elem } => part(elem),
            Ty::Tuple { elems, .. } => elems.iter().all(part),
            Ty::Named { args, .. } | Ty::Assoc { args, .. } => args.iter().all(part),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                part(ret) && params.iter().all(part)
            }
            _ => true,
        }
    }
    args.iter()
        .any(|t| !fits(t, ARGUMENT_DEPTH, &mut { ARGUMENT_SIZE }))
}

/// The error of a program with a declared type at ever larger types.
fn ever_larger(what: String) -> crate::Error {
    crate::Error {
        kind: crate::ErrorKind::Unsupported,
        function: None,
        message: format!("{what}, so it cannot be compiled once per type"),
        path: vec![],
    }
}

#[test]
fn type_arguments_are_bounded_in_depth_and_in_size() {
    let nested = |n, grow: fn(Ty) -> Ty| [(0..n).fold(Ty::Bool, |t, _| grow(t))];
    let slice = |t| Ty::Slice { elem: Box::new(t) };
    assert!(!too_large(&nested(ARGUMENT_DEPTH - 1, slice)));
    assert!(too_large(&nested(ARGUMENT_DEPTH, slice)));
    // A pair of pairs: 2^n values under 2^n - 1 pairs.
    let pair = |t: Ty| Ty::tuple(vec![t.clone(), t]);
    assert!(!too_large(&nested(15, pair)));
    assert!(too_large(&nested(16, pair)));
}

#[test]
fn type_imports_cannot_move_a_later_discovery_into_an_earlier_body() {
    let ty = |n| RTy::Array(Box::new(RTy::Bool), n);
    let index = Discovery {
        types: (0..5).map(|i| (ty(i), TypeId(i as usize))).collect(),
        ..Default::default()
    };
    let fixed = |t: &RTy| index.prior(t, 2).map(Some);
    let mut slots = vec![Some(TypeId(0)), Some(TypeId(2)), Some(TypeId(3))];
    let old = [ty(0), ty(2), ty(3)];
    // Type 4 is present in the finished image, but not yet at this point.
    for changed in [
        vec![ty(4), ty(2), ty(3)],
        vec![ty(3), ty(2)],
        vec![ty(2)],
        vec![ty(2), ty(3), ty(5)],
    ] {
        assert!(!remap(&mut slots, &old, &changed, fixed));
    }
    assert!(remap(&mut slots, &old, &[ty(2), ty(1), ty(3)], fixed));
    assert_eq!(slots, [Some(TypeId(2)), Some(TypeId(1)), Some(TypeId(3))]);
}

#[test]
fn relocated_instructions_depend_on_imports_and_aggregate_indices() {
    let slots = || Relocations {
        function_prefix: 2,
        type_prefix: 2,
        types: vec![Some(TypeId(0)), None, Some(TypeId(1))],
        callees: vec![1],
        data: vec![0],
    };
    let old = slots();
    let globals = [Type::Struct(4), Type::Enum(1)];
    let mut new = slots();
    new.type_prefix += 1;
    new.function_prefix += 1;
    assert!(new.same_mapping(&old, &globals, &globals));
    for changed in [
        [Type::Struct(3), Type::Enum(1)],
        [Type::Struct(4), Type::Enum(0)],
    ] {
        assert!(!new.same_mapping(&old, &changed, &globals));
    }
    new.callees[0] = 0;
    assert!(!new.same_mapping(&old, &globals, &globals));
    new = slots();
    new.data[0] = 1;
    assert!(!new.same_mapping(&old, &globals, &globals));
    new = slots();
    new.types.swap(0, 2);
    assert!(!new.same_mapping(&old, &globals, &globals));
}
