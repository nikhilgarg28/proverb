//! Portable Core for developer commands. The compiler installs the prefix
//! itself. A file supplies only declarations after it and never a verdict.
use crate::pipeline::{Chapter13, Chapter13Source, Failure, Loaded, Result};
use proverb_core::chapter13::{self as c, terms::with_store};
use proverb_erase::chapter13::{Checked13, Erasure, Foreign, Specialization};
use proverb_target::Target;
use serde::{Deserialize, Serialize};

fn invalid(why: impl std::fmt::Display) -> Failure {
    Failure::new(
        900,
        format!("invalid core JSON: {why}"),
        "Supply an exported Chapter 13 program or fixture.",
    )
}

#[derive(Deserialize)]
struct Input {
    #[serde(default)]
    target: Option<Target>,
    #[serde(default)]
    main: Option<String>,
    #[serde(default)]
    foreign: Foreign,
    program: c::Program,
    #[serde(default)]
    fills: Option<c::Fills>,
}

#[derive(Serialize)]
struct Output<'a> {
    target: Target,
    library: Option<[u8; 32]>,
    main: &'a Option<String>,
    foreign: &'a Foreign,
    program: c::Program,
}

pub fn read(text: &str) -> Result<Chapter13> {
    // Select the term store before reading any term. A fixture from
    // Lean is relative to the prelude, never to the shipped library.
    let mut decoder = serde_json::Deserializer::from_str(text);
    decoder.disable_recursion_limit();
    let mut value = serde_json::Value::deserialize(&mut decoder).map_err(invalid)?;
    decoder.end().map_err(invalid)?;
    if value.get("program").is_none() {
        value = serde_json::json!({"program": value});
    }
    let library = if value.get("library").is_some_and(|v| !v.is_null()) {
        let stamp: [u8; 32] = serde_json::from_value(value["library"].take()).map_err(invalid)?;
        if stamp != proverb_sysroot::STAMP {
            return Err(invalid(
                "the standard library revision differs from this compiler",
            ));
        }
        let target: Target = serde_json::from_value(value["target"].clone()).map_err(invalid)?;
        Some(crate::sysroot::load(target)?)
    } else {
        None
    };
    let mut store = library
        .as_ref()
        .map_or_else(c::new_store, |l| l.new_store());
    let input: Input = with_store(&mut store, || serde_json::from_value(value)).map_err(invalid)?;
    let mut target = input.target.unwrap_or(Target::LITTLE_64);
    if let Some(width) = input.program.pointer_width {
        if input.target.is_some() && target.pointer_width.bits() != width {
            return Err(invalid("target and Core pointer widths disagree"));
        }
        let width = proverb_target::PointerWidth::from_bits(width)
            .ok_or_else(|| invalid("invalid pointer width"))?;
        target = target.with_pointer_width(width);
    }
    if input.target.is_some() && target.scalar_align != input.program.scalar_align {
        return Err(invalid("target and Core scalar alignments disagree"));
    }
    target.scalar_align = input.program.scalar_align;
    let prefix = library
        .as_ref()
        .map_or_else(|| c::prelude(), |l| &l.program);
    let mut program = input.program.complete_after(&mut store, prefix);
    if let Some(fills) = input.fills {
        program = program.filled(&mut store, &fills);
    }
    let main = input.main.or_else(|| {
        let mut names = program.bodies.names();
        names.any(|n| n == "main").then(|| "main".into())
    });
    Ok(Chapter13 {
        store,
        program,
        logic: None,
        target,
        source: Chapter13Source {
            main,
            foreign: input.foreign,
            library_kernel: library.and_then(|l| l.kernel.clone()),
            ..Default::default()
        },
    })
}

pub fn elaborate(
    options: &crate::build_options::Options,
    package: Option<crate::pipeline::PackageInput<'_>>,
    print: bool,
) -> Result<()> {
    let mut timings = crate::timings::Timings::new();
    let Loaded { core, metadata } = crate::pipeline::load(
        options,
        &mut timings,
        &mut Default::default(),
        package,
        crate::pipeline::Consumer::Complete,
    )?;
    let Chapter13 {
        mut store,
        mut program,
        source,
        target,
        logic: _,
    } = core;
    crate::build::check_chapter13(
        &source,
        &metadata,
        options,
        &mut timings,
        &mut store,
        &mut program,
    )?;
    if print {
        let library = if options.standard.is_none() {
            Some(crate::sysroot::load(target)?)
        } else {
            None
        };
        let prefix = library
            .as_ref()
            .map_or_else(|| c::prelude(), |l| &l.program);
        let output = Output {
            target,
            library: library.as_ref().map(|_| proverb_sysroot::STAMP),
            main: &source.main,
            foreign: &source.foreign,
            program: program
                .declarations_after(prefix)
                .ok_or_else(|| invalid("the checked prefix changed"))?
                .without_snapshots(
                    prefix
                        .definitions
                        .iter()
                        .next_back()
                        .map(|d| d.name.as_str()),
                ),
        };
        let json = with_store(&mut store, || serde_json::to_string(&output)).map_err(invalid)?;
        println!("{json}");
    }
    Ok(())
}

/// `gen.recursion` and `mem.block.uninit` for a program that the rest of Core accepts.
pub(crate) fn follow_instances(program: &c::Program, library_checked: bool) -> c::check::Chk<()> {
    use proverb_core::generics::instances::{Instances, Library, Rejected};
    let library = match library_checked {
        true => Library::Checked,
        false => Library::Follow,
    };
    let found = Instances::default().check(program, library);
    found.rejected.map_or(Ok(()), |e| Err(Rejected::error(e)))
}

pub fn erase(
    text: &str,
    threads: usize,
) -> std::result::Result<proverb_erase::Program, (&'static str, String)> {
    let Chapter13 {
        mut store,
        program,
        source,
        target,
        logic: _,
    } = read(text).map_err(|e| ("P0900", e.message))?;
    let checked = Checked13::verifying_parallel(
        &mut store,
        &program,
        source.library_kernel.as_deref(),
        threads,
    )
    .and_then(|checked| {
        follow_instances(checked.program(), source.library_kernel.is_some())?;
        Ok(checked)
    })
    .map_err(|e| ("P0900", format!("core rejected the program: {e}")))?;
    Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
        .and_then(|e| e.collect_foreign(threads, &source.foreign))
        .map_err(|e| ("P0901", e.to_string()))
}

/// Batch entry point for lean/owned-mutants.py. Each row has its own
/// store and is checked against the same stamped library as elab --core.
#[test]
fn owned_mutants() {
    use std::io::{BufRead, Write};
    let Some(dir) = std::env::var_os("PROVERB_OWNED_MUTANTS") else {
        return;
    };
    let dir = std::path::Path::new(&dir);
    let input = std::fs::File::open(dir.join("inputs.jsonl")).unwrap();
    let mut output = std::fs::File::create(dir.join("rules.txt")).unwrap();
    for row in std::io::BufReader::new(input).lines() {
        let mut core = read(&row.unwrap()).unwrap_or_else(|e| panic!("{}", e.message));
        let rule = c::check::check_parallel(
            &mut core.store,
            &core.program,
            None,
            core.source.library_kernel.as_deref(),
            1,
        )
        .map_or_else(|e| e.rule.to_string(), |_| "accept".to_owned());
        writeln!(output, "{rule}").unwrap();
    }
}
