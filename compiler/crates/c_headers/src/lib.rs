//! Each C import block checked against its header (`trust.import.check`).
//!
//! The declarations of a `use "x.h" { .. }` block are complete in
//! themselves; the header only confirms them. For each header the loader
//! writes one C translation unit, a probe, that includes the header and
//! states each declaration: a function is required to be declared and
//! is then declared again with the block's prototype, which C rejects
//! unless the two types are compatible; a layout or a value is a
//! compile-time assertion. The target C compiler checks the probe
//! without generating code, and each error it reports on a probe line is
//! the declaration written there.
//!
//! A quoted header is found next to the importing file first, then on the
//! compiler's own include path (`-iquote`, then the system directories).

use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::{Code, Diagnostic, Kind as K, Node, Span};
use proverb_types::items::Generic;
use proverb_types::{IntTy, Kind, Std, Ty};
use std::{
    collections::HashMap,
    fmt::Write as _,
    path::{Path, PathBuf},
    process::Command,
};

mod confirmed;
pub use confirmed::Confirmed;

/// A header that cannot be read, does not compile, or cannot be checked
/// because there is no C compiler.
pub const HEADER_UNAVAILABLE: Code = Code(908);
/// A declaration of an import block that its header contradicts.
pub const HEADER_MISMATCH: Code = Code(909);

/// What a probe line asserts about one declaration.
#[derive(Clone, Copy, Debug)]
enum Claim {
    Prototype,
    Macro,
    Size,
    Field,
    Value,
    /// The C compiler's `char` and `long` are those of the target.
    Model,
}

/// One header and the assertions that check a block against it.
#[derive(Clone, Debug)]
pub struct Probe {
    file: usize,
    /// The importing file's directory, searched first, when the file
    /// is on disk.
    dir: Option<PathBuf>,
    header: String,
    /// Where the header's name is written.
    span: Span,
    text: String,
    /// The line of the `#include`.
    include: u32,
    /// Probe lines, each with the declaration it states and its name.
    claims: Vec<(u32, Span, String, Claim)>,
}

/// What of a file concerns C.
#[derive(Debug, Default, PartialEq)]
pub struct Concern {
    /// The nodes of its import blocks.
    blocks: Vec<u32>,
    /// Whether it has a declaration with the word `extern`.
    exports: bool,
}

impl Concern {
    pub fn of(file: &proverb_resolve::File) -> Self {
        let mut concern = Self::default();
        for node in file.parsed.tree.all() {
            match node.kind() {
                K::Extern => concern.exports = true,
                K::ForeignBlock => concern.blocks.push(node.index()),
                _ => (),
            }
        }
        concern
    }

    /// Whether it has a declaration that C can see, or one of C's.
    pub fn any(&self) -> bool {
        self.exports || !self.blocks.is_empty()
    }
}

/// The items of the files with import blocks, by their nodes.
fn importing(resolved: &Resolved, concerns: &[&Concern]) -> HashMap<(u32, u32), ItemId> {
    if concerns.iter().all(|concern| concern.blocks.is_empty()) {
        return HashMap::new();
    }
    let items = resolved.world.items.iter();
    let items = items.filter(|(_, item)| !concerns[item.file.0 as usize].blocks.is_empty());
    items
        .map(|(id, item)| ((item.file.0, item.node), id))
        .collect()
}

/// The probes for every import block of the program, and the
/// declarations no probe can state. A declaration that cannot be stated
/// is an error, never skipped.
pub fn probes(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    c: proverb_target::CModel,
    concerns: &[&Concern],
) -> (Vec<Probe>, Vec<(usize, Diagnostic)>) {
    let world = &resolved.world;
    let items = importing(resolved, concerns);
    let mut probes = Vec::new();
    let mut errors = Vec::new();
    for (index, source) in world.files.iter().enumerate() {
        let file = FileId(index as u32);
        if world.beside_std(file) {
            continue;
        }
        let tree = &source.parsed.tree;
        for block in concerns[index].blocks.iter().map(|&at| tree.node(at)) {
            let (Some(name), Some(list)) = (block.child(K::Str), block.child(K::ItemList)) else {
                continue;
            };
            let Some(header) = proverb_syntax::lex::string_value(name.text(&source.text)) else {
                continue;
            };
            let dir = Path::new(&source.path)
                .parent()
                .map(|p| {
                    if p.as_os_str().is_empty() {
                        Path::new(".")
                    } else {
                        p
                    }
                })
                .and_then(|p| p.canonicalize().ok());
            let mut writer = Writer {
                resolved,
                sigs,
                items: &items,
                file,
                uses: resolved.files[file.0 as usize]
                    .uses
                    .iter()
                    .map(|u| (u.at, u.def))
                    .collect(),
                text: String::new(),
                line: 1,
                claims: Vec::new(),
                errors: Vec::new(),
            };
            if header.contains(['"', '\n', '\r', '\\']) {
                writer.errors.push(Diagnostic::new(
                    HEADER_UNAVAILABLE,
                    "a C header's name cannot hold a quote, a backslash or a line break",
                    name.span(),
                    "this header name",
                ));
            }
            writer.line_out("#include <stddef.h>");
            writer.line_out("#include <stdint.h>");
            writer.line_out("#include <stdbool.h>");
            writer.line_out("#include <limits.h>");
            // the C names of `std::ffi` stand for the target's integer types
            writer.claim(
                &format!(
                    "_Static_assert((CHAR_MIN < 0) == {} && sizeof(long) * CHAR_BIT == {}, \"the C model\");",
                    u8::from(c.char_signed),
                    c.long.bits()
                ),
                name.span(),
                &header,
                Claim::Model,
            );
            let include = writer.line;
            writer.line_out(&format!("#include \"{header}\""));
            for item in list.children() {
                match item.kind() {
                    K::FnItem => writer.function(item),
                    K::StructItem => writer.structure(item),
                    K::ConstItem => writer.constant(item),
                    _ => {}
                }
            }
            errors.extend(writer.errors.drain(..).map(|d| (index, d)));
            probes.push(Probe {
                file: index,
                dir,
                header,
                span: name.span(),
                text: writer.text,
                include,
                claims: writer.claims,
            });
        }
    }
    (probes, errors)
}

/// A pointer to `inner`, as written at `at`: `const Ptr<T>` points to a
/// `const` `T` (`trust.import.types`), which C spells `T const *` for
/// any `T`, a pointer type included.
fn pointer_to(inner: String, at: Option<Node<'_>>) -> String {
    if at.and_then(proverb_syntax::const_mark).is_some() {
        format!("{inner} const *")
    } else {
        format!("{inner} *")
    }
}

/// What a type has at run time once its parts with no run-time form are
/// left out, with where that part is written.
enum Part<'t> {
    Nothing,
    One(Option<Node<'t>>, Ty),
    Several,
}

/// The parts of a tuple written at `at`, when it writes `n` of them.
fn written_parts(at: Option<Node<'_>>, n: usize) -> Vec<Option<Node<'_>>> {
    let parts: Vec<_> = at
        .filter(|n| matches!(n.kind(), K::TupleType | K::NamedRet))
        .map(|n| n.children().filter(|c| !c.is_token()).collect())
        .unwrap_or_default();
    if parts.len() != n {
        return vec![None; n];
    }
    parts
        .into_iter()
        .map(|c| match c.kind() {
            K::Param => type_node(c),
            _ => Some(c),
        })
        .collect()
}

struct Writer<'a> {
    resolved: &'a Resolved,
    sigs: &'a proverb_types::Sigs,
    items: &'a HashMap<(u32, u32), ItemId>,
    file: FileId,
    /// What each name of the file refers to, by its token.
    uses: HashMap<u32, proverb_resolve::Def>,
    text: String,
    line: u32,
    claims: Vec<(u32, Span, String, Claim)>,
    errors: Vec<Diagnostic>,
}

impl Writer<'_> {
    fn line_out(&mut self, s: &str) {
        self.text.push_str(s);
        self.text.push('\n');
        self.line += 1;
    }

    fn claim(&mut self, s: &str, at: Span, name: &str, claim: Claim) {
        self.claims.push((self.line, at, name.into(), claim));
        self.line_out(s);
    }

    fn item(&self, node: Node<'_>) -> Option<ItemId> {
        self.items.get(&(self.file.0, node.index())).copied()
    }

    fn no_c_type(&mut self, at: Span) {
        self.errors.push(Diagnostic::new(
            proverb_elab::codes::NOT_YET,
            "the compiler cannot check this type against a C header yet",
            at,
            "this type has no C spelling the compiler knows",
        ));
    }

    /// The part of `ty`, as written at `at`, that C sees: a tuple is its
    /// one part with a run-time form, since its logical parts, its proofs
    /// and its permissions are passed to no one.
    fn part<'t>(&self, generics: &[Generic], at: Option<Node<'t>>, ty: Ty) -> Part<'t> {
        if proverb_types::phantom(self.sigs, generics, ty) == Some(true) {
            return Part::Nothing;
        }
        let Kind::Tuple(parts) = self.sigs.interner.global_kind(ty) else {
            return Part::One(at, ty);
        };
        let parts = self.sigs.interner.global_list(parts);
        let mut seen = Part::Nothing;
        for (at, &ty) in written_parts(at, parts.len()).into_iter().zip(parts) {
            seen = match (seen, self.part(generics, at, ty)) {
                (seen, Part::Nothing) => seen,
                (Part::Nothing, part) => part,
                _ => return Part::Several,
            };
        }
        seen
    }

    /// The C type of a runtime type as it is written at `at`: a C type
    /// name of `std::ffi` is spelled as C spells it (`c_long` is `long`,
    /// not `int64_t`), since C compares prototypes by their types' names
    /// and not only their sizes. Elsewhere the type alone decides.
    fn spelled(&self, generics: &[Generic], at: Option<Node<'_>>, ty: Ty) -> Option<String> {
        if let Some(c) = at.and_then(|n| self.c_name(n)) {
            return Some(c.into());
        }
        let sigs = self.sigs;
        let pointee = |args| match sigs.interner.global_list(args) {
            [pointee] => Some(*pointee),
            _ => None,
        };
        match sigs.interner.global_kind(ty) {
            Kind::Std(Std::Ptr, args) => {
                let inner = self.spelled(generics, at.and_then(type_argument), pointee(args)?)?;
                Some(pointer_to(inner, at))
            }
            // Where its one part is a pointer, an option is that pointer or
            // null (`trust.layout`).
            Kind::Adt(id, args)
                if Some(id) == self.resolved.world.lang_item("option")
                    && let Some(held) = pointee(args)
                    && let Part::One(ptr, held) =
                        self.part(generics, at.and_then(type_argument), held)
                    && let Kind::Std(Std::Ptr, _) = sigs.interner.global_kind(held) =>
            {
                self.spelled(generics, ptr, held)
            }
            _ => self.c_type(ty),
        }
    }

    /// The C name of a type written as one of `std::ffi`'s C type names
    /// (`trust.import.types`), which are language items.
    fn c_name(&self, n: Node<'_>) -> Option<&'static str> {
        let seg = n.children().filter(|c| c.kind() == K::PathSeg).last()?;
        let name = seg.children().find(|c| c.kind() == K::Ident)?;
        let proverb_resolve::Def::Item(id) = *self.uses.get(&name.index())? else {
            return None;
        };
        let world = &self.resolved.world;
        C_NAMES
            .iter()
            .find(|(lang, _)| world.is_lang(id, lang))
            .map(|(_, c)| *c)
    }

    /// The C type of a runtime type that is no pointer, as an abstract
    /// declarator.
    fn c_type(&self, ty: Ty) -> Option<String> {
        let sigs = self.sigs;
        let kind = sigs.interner.global_kind(ty);
        Some(match kind {
            Kind::Int(int) => match int {
                IntTy::I8 => "int8_t",
                IntTy::I16 => "int16_t",
                IntTy::I32 => "int32_t",
                IntTy::I64 => "int64_t",
                IntTy::Isize => "ptrdiff_t",
                IntTy::U8 => "uint8_t",
                IntTy::U16 => "uint16_t",
                IntTy::U32 => "uint32_t",
                IntTy::U64 => "uint64_t",
                IntTy::Usize => "size_t",
                IntTy::I128 | IntTy::U128 => return None,
            }
            .into(),
            Kind::Bool => "bool".into(),
            Kind::Adt(id, args) if sigs.interner.global_list(args).is_empty() => {
                format!("struct {}", self.imported_struct(id)?)
            }
            _ => return None,
        })
    }

    /// The C tag of a struct declared in an import block.
    fn imported_struct(&self, id: ItemId) -> Option<String> {
        let item = self.resolved.world.item(id);
        let tree = &self.resolved.world.file(item.file).parsed.tree;
        let in_block = tree.all().any(|block| {
            block.kind() == K::ForeignBlock
                && block.child(K::ItemList).is_some_and(|list| {
                    list.children()
                        .any(|n| n.kind() == K::StructItem && n.index() == item.node)
                })
        });
        in_block.then(|| item.name.clone())
    }

    fn function(&mut self, node: Node<'_>) {
        let Some(id) = self.item(node) else { return };
        let Some(fid) = self.sigs.fn_of_item.get(&id) else {
            return;
        };
        let f = &self.sigs.fns[fid.0 as usize];
        if f.logic {
            return;
        }
        let written: Vec<Node<'_>> = node
            .child(K::Params)
            .map(|ps| ps.children().filter(|p| p.kind() == K::Param).collect())
            .unwrap_or_default();
        let written = |i: usize| {
            (written.len() == f.params.len())
                .then(|| type_node(written[i]).map(unreferenced))
                .flatten()
        };
        let mut params = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let c = match self.part(&f.generics, written(i), p.ty) {
                Part::Nothing => continue,
                Part::One(at, ty) => self.spelled(&f.generics, at, ty),
                Part::Several => None,
            };
            let Some(c) = c else {
                self.no_c_type(p.span);
                return;
            };
            params.push(match p.mode {
                proverb_types::Mode::Val => c,
                _ => format!("{c} *"),
            });
        }
        let ret = node.child(K::Ret).and_then(|r| {
            let Some(named) = r.child(K::NamedRet) else {
                return type_node(r);
            };
            // One named result is that result, not a tuple of it.
            let mut results = named.children().filter(|c| c.kind() == K::Param);
            match (results.next(), results.next()) {
                (Some(one), None) => type_node(one),
                _ => Some(named),
            }
        });
        let result = match self.part(&f.generics, ret, f.ret) {
            Part::Nothing => Some("void".to_string()),
            Part::One(at, ty) => self.spelled(&f.generics, at, ty),
            Part::Several => None,
        };
        let Some(result) = result else {
            self.no_c_type(f.ret_span.unwrap_or(f.name_span));
            return;
        };
        let params = if params.is_empty() {
            "void".to_string()
        } else {
            params.join(", ")
        };
        let name = f.name.clone();
        self.line_out(&format!("#ifdef {name}"));
        self.claim(
            "_Static_assert(0, \"a macro\");",
            f.name_span,
            &name,
            Claim::Macro,
        );
        self.line_out("#else");
        self.claim(
            &format!(
                "_Static_assert(sizeof(&{name}) > 0, \"declared\"); extern {result} {name}({params});"
            ),
            f.name_span,
            &name,
            Claim::Prototype,
        );
        self.line_out("#endif");
    }

    fn structure(&mut self, node: Node<'_>) {
        let Some(id) = self.item(node) else { return };
        let Some(adt) = self.sigs.adts.get(&id) else {
            return;
        };
        // `struct sqlite3;` exists only behind a pointer: C has nothing
        // to compare
        if node.child(K::FieldList).is_none() {
            return;
        }
        let written: Vec<Node<'_>> = node
            .child(K::FieldList)
            .map(|l| l.children().filter(|f| f.kind() == K::Field).collect())
            .unwrap_or_default();
        let mut fields = Vec::new();
        for (i, f) in adt.fields.iter().enumerate() {
            let at = (written.len() == adt.fields.len())
                .then(|| type_node(written[i]))
                .flatten();
            match self.spelled(&adt.generics, at, f.ty) {
                Some(c) => fields.push((f, c)),
                None => {
                    self.no_c_type(f.span);
                    return;
                }
            }
        }
        let item = self.resolved.world.item(id);
        let (name, at) = (adt.name.clone(), item.name_span);
        let mine = format!("pv_check_{}", id.0);
        let mut decl = format!("struct {mine} {{");
        for (f, c) in &fields {
            write!(decl, " {c} {};", f.name).unwrap();
        }
        decl.push_str(" };");
        self.line_out(&decl);
        self.claim(
            &format!(
                "_Static_assert(sizeof(struct {name}) == sizeof(struct {mine}) && _Alignof(struct {name}) == _Alignof(struct {mine}), \"the size\");"
            ),
            at,
            &name,
            Claim::Size,
        );
        for (f, c) in &fields {
            let field = &f.name;
            self.claim(
                &format!(
                    "_Static_assert(offsetof(struct {name}, {field}) == offsetof(struct {mine}, {field}) && __builtin_types_compatible_p(__typeof__(((struct {name} *)0)->{field}), {c}), \"the field\");"
                ),
                f.span,
                field,
                Claim::Field,
            );
        }
    }

    fn constant(&mut self, node: Node<'_>) {
        let Some(name) = node.child(K::Ident) else {
            return;
        };
        let source = &self.resolved.world.file(self.file).text;
        let text = name.text(source).to_string();
        let value = node
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| !c.is_token());
        match value.and_then(|v| literal(v, source)) {
            Some(value) => self.claim(
                &format!("_Static_assert(({text}) == ({value}), \"the value\");"),
                name.span(),
                &text,
                Claim::Value,
            ),
            None => self.errors.push(Diagnostic::new(
                proverb_elab::codes::NOT_YET,
                "the compiler can check only a literal value against a C header yet",
                value.map_or(name.span(), |v| v.span()),
                "write the constant's value as a literal",
            )),
        }
    }
}

/// The language items of `std::ffi` and the C types they name.
const C_NAMES: [(&str, &str); 12] = [
    ("c.char", "char"),
    ("c.schar", "signed char"),
    ("c.uchar", "unsigned char"),
    ("c.short", "short"),
    ("c.ushort", "unsigned short"),
    ("c.int", "int"),
    ("c.uint", "unsigned int"),
    ("c.long", "long"),
    ("c.ulong", "unsigned long"),
    ("c.longlong", "long long"),
    ("c.ulonglong", "unsigned long long"),
    ("c.void", "void"),
];

/// The type written in a parameter, field or result.
fn type_node(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| type_node_kind(c.kind()))
}

/// The type a `&` or `&mut` parameter refers to: the C parameter is a
/// pointer to it.
fn unreferenced(n: Node<'_>) -> Node<'_> {
    match n.kind() {
        K::RefType => type_node(n).unwrap_or(n),
        _ => n,
    }
}

/// The one type argument written to a path type (`Ptr<c_char>`).
fn type_argument(n: Node<'_>) -> Option<Node<'_>> {
    let args = n
        .children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()?
        .child(K::GenericArgs)
        .or_else(|| n.child(K::GenericArgs))?;
    let mut types = args.children().filter(|c| type_node_kind(c.kind()));
    let first = types.next()?;
    types.next().is_none().then_some(first)
}

fn type_node_kind(k: K) -> bool {
    matches!(
        k,
        K::PathType
            | K::RefType
            | K::TupleType
            | K::ArrayType
            | K::SliceType
            | K::QualifiedType
            | K::FnType
            | K::NeverType
    )
}

/// An integer or `bool` literal, as C writes it.
fn literal(n: Node<'_>, source: &str) -> Option<String> {
    match n.kind() {
        K::PrefixExpr if n.child(K::Minus).is_some() => {
            let inner = n.children().find(|c| !c.is_token())?;
            let value = literal(inner, source)?;
            value.strip_suffix("ULL").map(|v| format!("-{v}LL"))
        }
        K::Lit => {
            let token = n.children().next()?;
            match token.kind() {
                K::True => Some("1".into()),
                K::False => Some("0".into()),
                K::Int => {
                    let digits: String = token.text(source).chars().filter(|c| *c != '_').collect();
                    let (radix, body) = match digits.get(..2) {
                        Some("0x") => (16, &digits[2..]),
                        Some("0o") => (8, &digits[2..]),
                        Some("0b") => (2, &digits[2..]),
                        _ => (10, digits.as_str()),
                    };
                    let end = body
                        .find(|c: char| !c.is_digit(radix))
                        .unwrap_or(body.len());
                    let value = u64::from_str_radix(&body[..end], radix).ok()?;
                    Some(format!("{value}ULL"))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The host's C compiler, `$CC` or else `cc`, run in `scratch`, with
/// `dir` searched for quoted headers first.
pub fn host_compiler(scratch: &Path, dir: Option<&Path>) -> Command {
    let mut c = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()));
    c.current_dir(scratch);
    if let Some(dir) = dir {
        c.arg("-iquote").arg(dir);
    }
    c
}

/// Check every probe, each with a C compiler from `compiler`: given the
/// scratch directory the probe is written to and the importing file's
/// directory, it gives a command that runs in the scratch directory and
/// searches that directory for quoted headers first. The diagnostics are
/// each reported in the file of its import block; an error is the reason
/// a probe could not be run at all.
pub fn check<C>(probes: &[Probe], compiler: C) -> Result<Vec<(usize, Diagnostic)>, String>
where
    C: Fn(&Path, Option<&Path>) -> Result<Command, String> + Sync,
{
    let probes: Vec<_> = probes.iter().collect();
    let results = collect(&probes, |probe| run(probe, &compiler, |_| ()));
    let mut out = Vec::new();
    for (probe, result) in probes.iter().zip(results) {
        out.extend(result?.into_iter().map(|d| (probe.file, d)));
    }
    Ok(out)
}

/// What `f` gives for each probe, all at the same time.
fn collect<T: Send>(probes: &[&Probe], f: impl Fn(&Probe) -> T + Sync) -> Vec<T> {
    let f = &f;
    std::thread::scope(|scope| {
        let threads = probes.iter().map(|&probe| scope.spawn(move || f(probe)));
        let threads: Vec<_> = threads.collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// `accepted` sees the scratch directory of a probe that has no errors.
fn run<C>(
    probe: &Probe,
    compiler: &C,
    accepted: impl FnOnce(&Path),
) -> Result<Vec<Diagnostic>, String>
where
    C: Fn(&Path, Option<&Path>) -> Result<Command, String>,
{
    let scratch = std::env::temp_dir().join(format!(
        "proverb-header-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let io = |e: std::io::Error| {
        format!(
            "cannot write the C header probe in {}: {e}",
            scratch.display()
        )
    };
    std::fs::create_dir_all(&scratch).map_err(io)?;
    let result = (|| {
        std::fs::write(scratch.join("probe.c"), &probe.text).map_err(io)?;
        let mut command = compiler(&scratch, probe.dir.as_deref())?;
        command.args([
            "-std=c11",
            "-fsyntax-only",
            "-fdiagnostics-plain-output",
            "probe.c",
        ]);
        let output = match command.output() {
            Ok(output) => output,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(vec![
                    Diagnostic::new(
                        HEADER_UNAVAILABLE,
                        format!("no C compiler to check `{}` with", probe.header),
                        probe.span,
                        "checking this import needs the target's C compiler",
                    )
                    .help("install a C compiler, or name one with the CC environment variable"),
                ]);
            }
            Err(e) => {
                return Err(format!(
                    "cannot start the C header check: {e}. Command: {command:?}"
                ));
            }
        };
        if output.status.success() {
            accepted(&scratch);
            return Ok(vec![]);
        }
        Ok(diagnostics(probe, &String::from_utf8_lossy(&output.stderr)))
    })();
    let _ = std::fs::remove_dir_all(&scratch);
    result
}

/// The compiler's errors, each at the declaration its probe line states.
fn diagnostics(probe: &Probe, stderr: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut elsewhere = None;
    for line in stderr.lines() {
        let Some((_, message)) = line
            .split_once(": fatal error: ")
            .or_else(|| line.split_once(": error: "))
        else {
            continue;
        };
        let at = line
            .strip_prefix("probe.c:")
            .and_then(|rest| rest.split(':').next())
            .and_then(|n| n.parse::<u32>().ok());
        let Some(at) = at else {
            // an error inside the header, or a header it includes
            elsewhere.get_or_insert_with(|| line.to_string());
            continue;
        };
        if at == probe.include {
            out.push(
                Diagnostic::new(
                    HEADER_UNAVAILABLE,
                    format!("cannot read the C header `{}`", probe.header),
                    probe.span,
                    "not next to this file or on the C compiler's include path",
                )
                .help(format!("the C compiler reports: {message}")),
            );
            return out;
        }
        let Some((_, span, name, claim)) = probe.claims.iter().find(|c| c.0 == at) else {
            elsewhere.get_or_insert_with(|| line.to_string());
            continue;
        };
        if !seen.insert(at) {
            continue;
        }
        let header = &probe.header;
        let (code, text, label) = match claim {
            Claim::Prototype => (
                HEADER_MISMATCH,
                format!("`{name}` does not have this prototype in `{header}`"),
                "declared here",
            ),
            Claim::Macro => (
                proverb_elab::codes::NOT_YET,
                format!("the compiler cannot call the C macro `{name}` yet"),
                "a macro in the header",
            ),
            Claim::Size => (
                HEADER_MISMATCH,
                format!("`struct {name}` has another size or alignment in `{header}`"),
                "declared here",
            ),
            Claim::Field => (
                HEADER_MISMATCH,
                format!("field `{name}` has another offset or type in `{header}`"),
                "declared here",
            ),
            Claim::Value => (
                HEADER_MISMATCH,
                format!("`{name}` has another value in `{header}`"),
                "declared here",
            ),
            Claim::Model => (
                HEADER_MISMATCH,
                "the target's C compiler does not agree with the target on the sign of `char` or the width of `long`".to_string(),
                "checked with this header",
            ),
        };
        let d = Diagnostic::new(code, text, *span, label);
        out.push(match claim {
            Claim::Macro => d,
            _ if message.contains("static assert") => d,
            _ => d.help(format!("the C compiler reports: {message}")),
        });
    }
    if out.is_empty() {
        let detail = elsewhere.unwrap_or_else(|| stderr.trim().to_string());
        out.push(
            Diagnostic::new(
                HEADER_UNAVAILABLE,
                format!("the C header `{}` does not compile", probe.header),
                probe.span,
                "this header",
            )
            .help(format!("the C compiler reports: {detail}")),
        );
    }
    out
}

/// Each trusted function of an import block, by its program path, with
/// the C function it is: a build calls that symbol, and linking finds it.
pub fn imports(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    concerns: &[&Concern],
) -> Vec<(String, String)> {
    let world = &resolved.world;
    let items = importing(resolved, concerns);
    let mut out = Vec::new();
    for (index, concern) in concerns.iter().enumerate() {
        let file = FileId(index as u32);
        if world.beside_std(file) {
            continue;
        }
        let tree = &world.file(file).parsed.tree;
        let lists = concern.blocks.iter().map(|&at| tree.node(at));
        for decl in lists
            .filter_map(|block| block.child(K::ItemList))
            .flat_map(|l| l.children())
        {
            if decl.kind() != K::FnItem || decl.child(K::TrustedNote).is_none() {
                continue;
            }
            if let Some(id) = items.get(&(file.0, decl.index()))
                && let Some(f) = sigs.fn_of_item.get(id)
                && !sigs.fns[f.0 as usize].logic
            {
                out.push((
                    proverb_types::typed_out::fn_path(resolved, sigs, *f),
                    world.item(*id).name.clone(),
                ));
            }
        }
    }
    out
}
