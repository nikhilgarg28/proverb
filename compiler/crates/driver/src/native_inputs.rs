//! Layout dependencies of an already verified runtime program. Implicit
//! primitive and pointer lookups stay in the common object context.
use proverb_erase::{Program, Stmt, Type, TypeId, Value};
use serde::Serialize;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Default)]
pub(crate) struct ObjectKey {
    hash: blake3::Hasher,
    buffer: Vec<u8>,
}

impl ObjectKey {
    pub fn record(&mut self, value: &impl Serialize) {
        // The JSON serializer emits many short writes for each IR body.
        // Hash the same bytes in a batch and reuse the allocation.
        serde_json::to_writer(&mut self.buffer, value).expect("native input is serializable");
        self.hash.update(&self.buffer);
        self.buffer.clear();
    }

    pub fn record_digest(&mut self, digest: blake3::Hash) {
        self.hash.update(digest.as_bytes());
    }

    pub fn finalize(&self) -> blake3::Hash {
        self.hash.finalize()
    }

    pub fn finalize_reset(&mut self) -> blake3::Hash {
        let digest = self.finalize();
        self.hash.reset();
        digest
    }
}

pub struct LayoutInputs<'p> {
    program: &'p Program,
    ids: HashMap<&'p Type, usize>,
    common: BTreeSet<usize>,
}

impl<'p> LayoutInputs<'p> {
    pub fn new(program: &'p Program, context: &mut ObjectKey) -> Self {
        let ids = program
            .types
            .iter()
            .enumerate()
            .map(|(i, t)| (t, i))
            .collect();
        let mut inputs = Self {
            program,
            ids,
            common: BTreeSet::new(),
        };
        // The backend looks up implicit types by value for literals, address
        // expressions and indirect calls. Static declarations span partitions.
        let mut roots: Vec<_> = program
            .types
            .iter()
            .enumerate()
            .filter(|(_, ty)| !matches!(ty, Type::Struct(_) | Type::Enum(_)))
            .map(|(i, _)| TypeId(i))
            .collect();
        roots.extend(program.statics.iter().map(|s| s.ty));
        inputs.common = inputs.record(context, roots);
        inputs
    }

    pub fn record_part(
        &self,
        hash: &mut ObjectKey,
        defined: &BTreeSet<usize>,
        references: &BTreeSet<usize>,
    ) {
        let mut roots = Vec::new();
        for id in defined {
            let f = &self.program.functions[*id];
            roots.push(f.result);
            roots.extend(f.locals.iter().map(|l| l.ty));
            for stmt in &f.statements {
                if let Stmt::Assign(_, value) = stmt {
                    match value {
                        Value::Struct(s, _) => roots.push(TypeId(self.ids[&Type::Struct(*s)])),
                        Value::Enum(e, ..) => roots.push(TypeId(self.ids[&Type::Enum(*e)])),
                        Value::PointerCast(_, t) => roots.push(*t),
                        _ => {}
                    }
                }
            }
        }
        for id in references.difference(defined) {
            let f = &self.program.functions[*id];
            roots.push(f.result);
            roots.extend(f.params.iter().map(|p| f.locals[p.local.0].ty));
        }
        self.record(hash, roots);
    }

    fn record(&self, hash: &mut ObjectKey, mut work: Vec<TypeId>) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        while let Some(TypeId(i)) = work.pop() {
            if self.common.contains(&i) || !seen.insert(i) {
                continue;
            }
            match &self.program.types[i] {
                Type::Array(t, _) | Type::Pointer(t) | Type::Slice(t) => work.push(*t),
                Type::FnPtr(params, result) => {
                    work.push(*result);
                    work.extend(params.iter().map(|(_, t)| *t));
                }
                Type::Struct(s) => {
                    work.extend(self.program.structs[*s].fields.iter().map(|f| f.ty))
                }
                Type::Enum(e) => work.extend(
                    self.program.enums[*e]
                        .variants
                        .iter()
                        .flat_map(|v| v.fields.iter().copied()),
                ),
                Type::Integer { .. }
                | Type::U32
                | Type::Char
                | Type::Unit
                | Type::Float(_)
                | Type::Bool => {}
            }
        }
        hash.record(&seen.len());
        for &i in &seen {
            let ty = &self.program.types[i];
            hash.record(&(i, ty));
            match ty {
                Type::Struct(s) => hash.record(&self.program.structs[*s]),
                Type::Enum(e) => hash.record(&self.program.enums[*e]),
                _ => {}
            }
        }
        seen
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_erase::{Field, Function, Linkage, Struct};

    #[test]
    fn buffering_preserves_native_key_bytes() {
        let digest = blake3::hash(b"imported signature");
        let mut direct = blake3::Hasher::new();
        let mut buffered = ObjectKey::default();
        let header = ("module-object", Some([42u8; 32]));
        crate::cache::encode(&mut direct, &header);
        buffered.record(&header);
        direct.update(digest.as_bytes());
        buffered.record_digest(digest);
        let body = vec![Stmt::Return(proverb_erase::Operand::U32(42))];
        crate::cache::encode(&mut direct, &body);
        buffered.record(&body);
        assert_eq!(buffered.finalize_reset(), direct.finalize());
        assert_eq!(buffered.finalize(), blake3::hash(b""));
    }

    fn aggregate(name: &str, field: usize) -> Struct {
        Struct {
            name: name.into(),
            linkage: Linkage::Internal,
            copy: true,
            discard: true,
            has_erased_fields: false,
            fields: vec![Field {
                name: "field".into(),
                ty: TypeId(field),
            }],
        }
    }

    fn key(program: &Program, defined: &[usize], imports: &[usize]) -> blake3::Hash {
        let mut context = ObjectKey::default();
        let inputs = LayoutInputs::new(program, &mut context);
        inputs.record_part(
            &mut context,
            &defined.iter().copied().collect(),
            &imports.iter().copied().collect(),
        );
        context.finalize()
    }

    #[test]
    fn nested_layouts_follow_definitions_and_imported_signatures() {
        let mut program = Program {
            types: vec![Type::Bool, Type::U32, Type::Struct(0), Type::Struct(1)],
            structs: vec![aggregate("Inner", 0), aggregate("Outer", 2)],
            functions: vec![Function {
                name: "value".into(),
                linkage: Linkage::Internal,
                params: vec![],
                result: TypeId(3),
                locals: vec![],
                body: None,
                statements: vec![],
            }],
            ..Program::default()
        };
        for (defined, imports) in [(&[0][..], &[][..]), (&[][..], &[0][..])] {
            let original = key(&program, defined, imports);
            let unrelated = key(&program, &[], &[]);
            program.structs.push(aggregate("Unused", 1));
            program.types.push(Type::Struct(2));
            assert_eq!(original, key(&program, defined, imports));
            program.structs[0].fields[0].ty = TypeId(1);
            assert_ne!(original, key(&program, defined, imports));
            assert_eq!(unrelated, key(&program, &[], &[]));
            program.structs[0].fields[0].ty = TypeId(0);
            program.types.pop();
            program.structs.pop();
        }
    }
}
