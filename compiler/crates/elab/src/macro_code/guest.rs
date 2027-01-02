//! The evaluator has no knowledge of output syntax. Its only authority
//! to construct code comes from the registered compiler declarations.
//! Inputs and results are handles local to one invocation.
use crate::from_typed::{Env, FactSearch, elaborate_program_over};
use proverb_core::chapter13 as c;
use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
use proverb_eval::{
    Budget,
    expressions::{
        ArrayOp, Collected, Expansion, Expressions, Name, NameOp, Quote, Scalar as Value,
    },
};
use proverb_store::terms::Store;
use proverb_target::Target;
use proverb_typed::{
    TypedDecl,
    place::{ExpansionFailure, Scalar},
};
use proverb_types::typed_out::macro_code::{ArrayMethod, Inputs, NameOp as Source, Rejection};
use std::collections::HashMap;

/// Constructors are numbered in this order. The consumer retains their
/// category, origin and hole types. Helpers can neither inspect a handle
/// nor mint one by naming a function like a supplied operation.
#[derive(Default)]
pub struct Operations<'a> {
    pub constructors: Vec<(&'a str, usize)>,
    pub arrays: &'a [(String, ArrayMethod)],
    pub views: Option<std::sync::Arc<dyn proverb_eval::expressions::RecordViews>>,
    pub names: Vec<(String, Source)>,
    pub outcomes: Vec<(String, u32, u32)>,
}

pub struct Guest {
    code: Expressions,
    functions: HashMap<String, usize>,
    outcomes: HashMap<String, (u32, u32)>,
}

fn message(stop: proverb_eval::Stop) -> String {
    use proverb_eval::{Bound, Stop};
    match stop {
        Stop::Stuck(reason) => reason,
        Stop::Abort => "the macro aborted".into(),
        Stop::Rejected { message, .. } => message.as_str().into(),
        Stop::Over(limit) => {
            let resource = match limit {
                Bound::Depth => "call depth",
                Bound::Steps => "step",
                Bound::Bytes => "memory",
            };
            format!("the macro exceeded its {resource} limit")
        }
    }
}

// This store contains only the compiler's fixed Core prelude. Every
// private program gets a fresh child store, including on cache hits.
struct Prelude {
    store: std::sync::Arc<Store>,
    program: c::Program,
    kernel: c::kernel::LibraryKernel,
}

impl Prelude {
    fn admit(mut store: Store, mut program: c::Program) -> Option<Self> {
        // Admission retains a copy of the library. Keep the immutable
        // rows shared by that copy and every private program built on it.
        program.freeze();
        let kernel = c::kernel::LibraryKernel::admit(&mut store, &program).ok()?;
        Some(Self {
            store: store.seal(),
            program,
            kernel,
        })
    }

    fn checked() -> Option<Self> {
        let mut store = c::new_store();
        Checked13::new(&mut store, c::prelude()).ok()?;
        Self::admit(store, c::prelude().clone())
    }

    fn restore(data: &[u8]) -> Option<Self> {
        let ((terms, program), tail): ((&[u8], &[u8]), _) = postcard::take_from_bytes(data).ok()?;
        if !tail.is_empty() {
            return None;
        }
        let base = std::sync::Arc::new(Store::read(terms).ok()?);
        let (program, tail) =
            c::terms::with_stored(&base, || postcard::take_from_bytes::<c::Program>(program))
                .ok()?;
        if !tail.is_empty() {
            return None;
        }
        Self::admit(Store::over_sealed(base), program)
    }
}

/// Check the exact standalone prelude before putting it in the compiler
/// image. Serialize into a new store so checking scratch terms stay private.
pub fn checked_prelude_image() -> Result<Vec<u8>, postcard::Error> {
    Checked13::new(&mut c::new_store(), c::prelude())
        .map_err(|_| postcard::Error::SerdeSerCustom)?;
    let mut store = c::new_store();
    let program = c::terms::with_ids(&mut store, || postcard::to_allocvec(c::prelude()))?;
    postcard::to_allocvec(&(store.write(), program))
}

// Identical across targets. Keep a slice of the mapped toolchain until a
// guest is requested. This never holds client code or evaluation results.
static IMAGE: std::sync::OnceLock<Box<dyn AsRef<[u8]> + Send + Sync>> = std::sync::OnceLock::new();

/// Only for the trusted sysroot reader, after checking the compiler stamp
/// (including the Lean export) and section digest. Never pass project data.
pub fn install_toolchain_prelude(image: impl AsRef<[u8]> + Send + Sync + 'static) {
    IMAGE.get_or_init(|| Box::new(image));
}

fn prelude() -> Option<&'static Prelude> {
    static PREFIX: std::sync::OnceLock<Option<Prelude>> = std::sync::OnceLock::new();
    PREFIX
        .get_or_init(|| {
            IMAGE
                .get()
                .and_then(|data| Prelude::restore(data.as_ref().as_ref()))
                .or_else(Prelude::checked)
        })
        .as_ref()
}

fn erase_guest(
    resolved: &proverb_resolve::Resolved,
    target: Target,
    runs: &[TypedDecl],
    prefix: Option<&Prelude>,
) -> Result<proverb_erase::Program, Rejection> {
    let mut store = prefix.map_or_else(c::new_store, |p| Store::over_sealed(p.store.clone()));
    let env = Env::on(target).with(&mut store, runs);
    let base = match prefix {
        Some(p) => &p.program,
        None => c::prelude(),
    };
    // Elaboration and checking extend the same admitted declarations.
    // Both verify the store lineage and the relevant prefix first.
    let kernel = prefix.map(|p| &p.kernel);
    let library = c::kernel::Base {
        program: base,
        kernel,
    };
    let (program, origins, _) =
        elaborate_program_over(&mut store, &env, runs, library, 1, None, None).map_err(|err| {
            let stop = crate::from_source::elaboration_stop(err);
            let source = crate::diagnostics::elaboration(&stop, resolved)
                .ok()
                .map(Box::new);
            Rejection {
                reason: stop.why,
                source,
            }
        })?;
    let mut program = program.after(base);
    // Core verifies both the program prefix and its store lineage.
    let checked =
        Checked13::filling_after(&mut store, &mut program, &FactSearch, kernel).map_err(|err| {
            let source = crate::diagnostics::rejection(&err, &origins, |file| {
                let f = resolved.world.files.get(file as usize)?;
                Some(f)
            })
            .ok()
            .map(Box::new);
            Rejection {
                reason: err.to_string(),
                source,
            }
        })?;
    erase_with(&checked, target, Specialization::AlwaysSpecialize, 1)
        .map_err(|err| err.to_string().into())
}

// For a stamped library image or the current in-memory prefix. Bind
// the executable to the exact typed closure, including transitive bodies.
// Constructor registration and caller-specific placement still run locally.
fn closure_key(runs: &[TypedDecl]) -> Result<[u8; 32], postcard::Error> {
    let mut hash = blake3::Hasher::new();
    serde_json::to_writer(&mut hash, runs).map_err(|_| postcard::Error::SerdeSerCustom)?;
    Ok(*hash.finalize().as_bytes())
}

pub fn checked_guest_image(
    resolved: &proverb_resolve::Resolved,
    target: Target,
    runs: &[TypedDecl],
) -> Result<Vec<u8>, postcard::Error> {
    let erased = erase_guest(resolved, target, runs, prelude())
        .map_err(|_| postcard::Error::SerdeSerCustom)?;
    encode_guest(target, runs, &erased)
}

fn encode_guest(
    target: Target,
    runs: &[TypedDecl],
    erased: &proverb_erase::Program,
) -> Result<Vec<u8>, postcard::Error> {
    postcard::to_allocvec(&(target, closure_key(runs)?, erased))
}

fn restore_guest(
    data: &[u8],
    target: Target,
    runs: &[TypedDecl],
) -> Option<proverb_erase::Program> {
    let ((stored, key), rest) = postcard::take_from_bytes::<(Target, [u8; 32])>(data).ok()?;
    if stored != target || key != closure_key(runs).ok()? {
        return None;
    }
    let (erased, tail) = postcard::take_from_bytes(rest).ok()?;
    tail.is_empty().then_some(erased)
}

#[cfg(test)]
#[path = "prefix_tests.rs"]
mod prefix_tests;

impl Guest {
    /// Elaborate, prove, check and erase the whole private closure once.
    /// The interpreter verifies the signatures of supplied primitives.
    pub fn compile(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        runs: &[TypedDecl],
        operations: Operations<'_>,
    ) -> Result<Self, Rejection> {
        Self::compile_with_image(resolved, target, runs, operations, None, None)
    }

    pub(super) fn compile_with_image(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        runs: &[TypedDecl],
        operations: Operations<'_>,
        image: Option<&[u8]>,
        local: Option<&proverb_types::typed_out::macro_code::LocalImage>,
    ) -> Result<Self, Rejection> {
        // Only the executable depends solely on the typed closure and target.
        // Bind current constructors and operations on every export, even a hit.
        let previous = image.or_else(|| local?.previous());
        let erased = match previous.and_then(|data| restore_guest(data, target, runs)) {
            Some(program) => {
                if let Some(local) = local {
                    local.reused();
                }
                program
            }
            None => {
                let program = erase_guest(resolved, target, runs, prelude())?;
                if let Some(local) = local
                    && let Ok(bytes) = encode_guest(target, runs, &program)
                {
                    local.offer(bytes);
                }
                program
            }
        };
        let mut functions = std::collections::HashMap::with_capacity(erased.functions.len());
        for (i, f) in erased.functions.iter().enumerate() {
            if functions.insert(f.name.clone(), i).is_some() {
                return Err(format!("duplicate macro function `{}`", f.name).into());
            }
        }
        let mut quotes = Vec::with_capacity(operations.constructors.len());
        for (name, holes) in operations.constructors {
            let template = u32::try_from(quotes.len())
                .map_err(|_| "too many macro constructors".to_string())?;
            quotes.push(Quote {
                function: *functions
                    .get(name)
                    .ok_or_else(|| format!("missing operation `{name}`"))?,
                template,
                holes,
            });
        }
        let mut arrays = Vec::with_capacity(operations.arrays.len());
        for (name, op) in operations.arrays {
            let op = match *op {
                ArrayMethod::Len => ArrayOp::Len,
                ArrayMethod::Blank => ArrayOp::Blank,
                ArrayMethod::Append => ArrayOp::Append,
                ArrayMethod::Rev => ArrayOp::Rev,
                ArrayMethod::Tail => ArrayOp::Tail,
                ArrayMethod::Index => ArrayOp::Index,
                ArrayMethod::IsEmpty => ArrayOp::IsEmpty,
                ArrayMethod::Get { some, none } => ArrayOp::Get { some, none },
            };
            if let Some(&index) = functions.get(name) {
                arrays.push((index, op));
            } else {
                // Generic library declarations produce one host binding for
                // each concrete instance emitted by AlwaysSpecialize.
                let prefix = format!("{name}<");
                let before = arrays.len();
                for (index, f) in erased.functions.iter().enumerate() {
                    if f.name.starts_with(&prefix) && f.name.ends_with('>') {
                        arrays.push((index, op));
                    }
                }
                if before == arrays.len() {
                    return Err(format!("missing operation `{name}`").into());
                }
            }
        }
        let mut names = Vec::with_capacity(operations.names.len());
        for (name, op) in operations.names {
            let function = *functions
                .get(&name)
                .ok_or_else(|| format!("missing operation `{name}`"))?;
            let op = match op {
                Source::Literal(text) => NameOp::Literal(Name::literal(text)),
                Source::Concat => NameOp::Concat,
                Source::Equal => NameOp::Equal,
                Source::NotEqual => NameOp::NotEqual,
                Source::ByteLen => NameOp::ByteLen,
                Source::ErrorAt | Source::ErrorAtSubject => NameOp::ErrorAt,
                Source::Source => NameOp::Source,
                Source::FunctionParameters => NameOp::FunctionParameters,
                Source::ParameterMode => NameOp::ParameterMode,
                Source::ModeEqual(eq) => NameOp::ModeEqual(eq),
                Source::Subject | Source::FunctionName => NameOp::Subject,
                Source::AsStruct => NameOp::AsStruct,
                Source::AsEnum => NameOp::AsEnum,
                Source::RecordFields(discard) => NameOp::RecordFields(
                    discard,
                    operations
                        .views
                        .clone()
                        .ok_or_else(|| "missing record metadata".to_string())?,
                ),
                Source::RecordName => NameOp::RecordName(
                    operations
                        .views
                        .clone()
                        .ok_or_else(|| "missing record metadata".to_string())?,
                ),
                Source::Field => NameOp::Field,
                Source::ParameterName => NameOp::ParameterName,
                Source::Parameters => NameOp::Parameters,
                Source::GetAttribute(id) => NameOp::GetAttribute(id.0),
                Source::HasAttribute(id) => NameOp::HasAttribute(id.0),
                Source::Variable => NameOp::Variable,
                Source::BindVariant => NameOp::BindVariant,
                Source::Payloads => NameOp::Payloads,
            };
            names.push((function, op));
        }
        let code = Expressions::with_ops(erased, &quotes, &arrays, &names).map_err(message)?;
        let outcomes = operations
            .outcomes
            .into_iter()
            .map(|(path, ok, err)| (path, (ok, err)))
            .collect::<std::collections::HashMap<_, _>>();
        Ok(Self {
            code,
            functions,
            outcomes,
        })
    }

    /// A successful evaluation selects a result, possibly an input or a
    /// shared subgraph. Placement is a separate, category-specific step.
    pub fn evaluate(
        &self,
        name: &str,
        inputs: &Inputs,
        budget: Budget,
    ) -> Result<Expansion, ExpansionFailure> {
        let entry = self
            .functions
            .get(name)
            .ok_or_else(|| format!("missing macro function `{name}`"))?;
        let mut prepared = self.code.entry(*entry).map_err(message)?;
        if let Some(&(ok, err)) = self.outcomes.get(name) {
            prepared = prepared.returning_result(ok, err).map_err(message)?;
        }
        fn guest(value: Scalar) -> Value {
            match value {
                Scalar::Bool(b) => Value::Bool(b),
                Scalar::Int(n) => Value::Int(n),
                Scalar::Char(c) => Value::Char(c),
            }
        }
        let args = inputs
            .constants
            .iter()
            .map(|&(i, value)| (i, guest(value)))
            .collect::<Vec<_>>();
        use proverb_eval::expressions::RecordValue as Field;
        use proverb_types::typed_out::macro_code::RecordValue;
        fn field_value(v: &RecordValue) -> Field {
            match v {
                RecordValue::Text(text) => {
                    Field::Text(proverb_eval::expressions::Name::literal(text.clone()))
                }
                RecordValue::Scalar(s) => Field::Scalar(guest(*s)),
                RecordValue::Variant(name, fields) => {
                    Field::Variant(name.clone(), fields.iter().map(field_value).collect())
                }
                RecordValue::Record(fields) => Field::Record(
                    fields
                        .iter()
                        .map(|(k, v)| (k.clone(), field_value(v)))
                        .collect(),
                ),
                RecordValue::Array(xs) => Field::Array(xs.iter().map(field_value).collect()),
                RecordValue::Repeat(x, n) => Field::Repeat(Box::new(field_value(x)), *n),
            }
        }
        let field_value = |field: &Option<RecordValue>| field.as_ref().map(field_value);
        let options = inputs
            .options
            .as_ref()
            .map(|fields| fields.iter().map(field_value).collect::<Vec<_>>());
        let declaration = inputs.fields.as_ref().map(|(_, view)| view);
        let attributes = declaration
            .and_then(|view| view.attributes.as_deref())
            .map(|rows| {
                rows.iter()
                    .map(|row| {
                        row.iter()
                            .map(|a| proverb_eval::expressions::Attribute {
                                key: a.key,
                                fields: a
                                    .fields
                                    .as_ref()
                                    .map(|v| v.iter().map(field_value).collect()),
                            })
                            .collect()
                    })
                    .collect::<Vec<_>>()
            });
        let subject = declaration
            .and_then(|s| s.name.as_ref())
            .map(|name| Name::literal(name.to_string()));
        let names = declaration
            .and_then(|s| s.field_names.as_deref())
            .map(|fields| {
                fields
                    .iter()
                    .cloned()
                    .map(Name::literal)
                    .collect::<Vec<_>>()
            });
        let parameters: Vec<_> = declaration
            .into_iter()
            .flat_map(|s| s.parameters.iter().cloned().map(Name::literal))
            .collect();
        let tail = match (&inputs.fields, inputs.rest) {
            (Some(_), Some(_)) => {
                return Err(
                    "a declaration view and a variadic tail need separate inputs"
                        .to_string()
                        .into(),
                );
            }
            (Some((parameter, view)), None) => Some(Collected::Fields {
                choices: inputs.choices,
                parameters: &parameters,
                parameter: *parameter,
                modes: view.modes.as_deref(),
                arities: view.arities.as_deref(),
                len: view.fields,
                name: subject.as_ref(),
                field_names: names.as_deref(),
                attributes: attributes.as_deref(),
            }),
            (None, Some(n)) if inputs.scalar_tail => Some(Collected::Scalars(n)),
            (None, Some(n)) => Some(Collected::Expressions(n)),
            (None, None) => None,
        };
        let text = inputs
            .spellings
            .iter()
            .map(|s| Name::literal(s.to_string()))
            .collect::<Vec<_>>();
        let tuples = inputs
            .tuples
            .iter()
            .map(|(i, parts)| (*i, parts.iter().copied().map(guest).collect::<Box<[_]>>()))
            .collect::<Vec<_>>();
        let names = inputs
            .names
            .iter()
            .map(|(i, s)| (*i, Name::literal(s.to_string())))
            .collect::<Vec<_>>();
        let (result, _) = prepared.expand_inputs(
            &args,
            &tuples,
            &names,
            tail,
            options.as_deref(),
            &text,
            budget,
        );
        result.map_err(|stop| proverb_typed::place::ExpansionFailure {
            argument: match &stop {
                // A declaration diagnostic stores zero for the subject
                // and one plus the field ordinal. Never cache source spans.
                proverb_eval::Stop::Rejected { argument, .. } => match &inputs.fields {
                    Some((parameter, _)) if argument == parameter => Some(0),
                    Some((_, view)) => prepared
                        .field_ordinal(view.fields, *argument)
                        .and_then(|i| i.checked_add(1)),
                    _ => Some(*argument),
                },
                _ => None,
            },
            reason: message(stop),
        })
    }
}
