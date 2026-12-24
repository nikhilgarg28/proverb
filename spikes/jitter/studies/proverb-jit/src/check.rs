use proverb_codegen::{EntrySource, Executable, Options, Prepared};
use proverb_core::check_memo::{CheckMemo, CheckReceipt};
use proverb_erase::{Program, Type};
use proverb_resolve::{PackageSource, parse_all, resolve_parsed, with_std};
use std::time::{Duration, Instant};

#[derive(Default)]
pub struct Receipts {
    source: Vec<CheckReceipt>,
    runtime: Vec<CheckReceipt>,
}
pub fn check_text(source: &str, prior: &mut Receipts) -> Result<Snapshot, String> {
    let start = Instant::now();
    let sources = with_std(vec![PackageSource {
        name: "demo".into(),
        standard: false,
        shown_under: "demo".into(),
        files: vec![("main.prvb".into(), source.into())],
    }]);
    let parsed = parse_all(&sources, 1);
    let resolved = resolve_parsed(sources, parsed, 1);
    if resolved.errors() != 0 {
        return Err(resolved.render());
    }
    let resolve = start.elapsed();
    let start = Instant::now();
    let typed = proverb_types::check_with_locals(&resolved, 1);
    if typed.errors() != 0 {
        return Err(typed.render(&resolved));
    }
    let types = start.elapsed();
    let start = Instant::now();
    let core = proverb_elab::elaborate(&resolved, &typed, 1);
    if !core.diags.is_empty() {
        return Err(core.render(&resolved));
    }
    let elab = start.elapsed();
    let start = Instant::now();
    // Separate contexts in this in-memory, single-toolchain session. An invalid
    // edit loses the prior receipts but cannot publish a partial check.
    let mut scoped = CheckMemo::new([1; 32], std::mem::take(&mut prior.source));
    let mut runtime = CheckMemo::new([2; 32], std::mem::take(&mut prior.runtime));
    if let Some((id, diag)) =
        proverb_elab::check_core_with_memo(&resolved, &core, 1, Some(&mut scoped))
    {
        let file = resolved.world.file(id);
        return Err(proverb_syntax::render_text(
            &proverb_syntax::Source::new(&file.path, &file.text),
            &diag,
        ));
    }
    let checked = proverb_erase::Checked::with_memo(&core.program, 1, &mut runtime)
        .map_err(|e| e.to_string())?;
    let checks = start.elapsed();
    let start = Instant::now();
    let exe = EntrySource::new(&checked)?.erase(1)?;
    let opts = Options {
        threads: 1,
        ..Default::default()
    };
    let prepared = Prepared::new(exe.program(), &opts)?;
    let p = prepared.program();
    exe.entry().check_program(p)?;
    if p.target
        .is_some_and(|t| t != proverb_target::Target::host())
        || !p.statics.is_empty()
        || p.functions.iter().any(|f| f.body.is_none())
        || p.types
            .iter()
            .any(|t| matches!(t, Type::Integer { bits: 128, .. }))
    {
        return Err(
            "prototype requires host target, no statics, trusted functions or i128/u128".into(),
        );
    }
    // Exact serialized IR bytes are HashMap keys, not a lossy fingerprint.
    let keys = p
        .functions
        .iter()
        .map(|f| serde_json::to_vec(f).map_err(|e| e.to_string()))
        .collect::<Result<_, _>>()?;
    let proof_counts = (runtime.reused, runtime.checked);
    *prior = Receipts {
        source: scoped.receipts(),
        runtime: runtime.receipts(),
    };
    Ok(Snapshot {
        phases: [resolve, types, elab, checks, start.elapsed()],
        exe,
        keys,
        proof_counts,
    })
}

pub struct Snapshot {
    exe: Executable,
    pub phases: [Duration; 5],
    pub proof_counts: (usize, usize),
    pub keys: Vec<Vec<u8>>,
}
impl Snapshot {
    pub fn program(&self) -> &Program {
        self.exe.program()
    }
    pub fn entry(&self) -> usize {
        self.exe.entry().function()
    }
    // A changed layout, function numbering or any changed signature invalidates
    // the whole JIT. The frontend has rechecked all source-level dependencies.
    pub fn compatible(&self, other: &Self) -> bool {
        let (a, b) = (self.program(), other.program());
        a.target == b.target
            && a.types == b.types
            && a.structs == b.structs
            && a.enums == b.enums
            && a.type_exports == b.type_exports
            && a.statics == b.statics
            && a.functions.len() == b.functions.len()
            && a.functions.iter().zip(&b.functions).all(|(f, g)| {
                f.name == g.name
                    && f.linkage == g.linkage
                    && f.result == g.result
                    && f.params == g.params
                    && f.params
                        .iter()
                        .all(|p| f.locals[p.local.0].ty == g.locals[p.local.0].ty)
            })
    }
}
