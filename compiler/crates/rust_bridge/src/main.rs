//! The compiler runs this in the place of rustc on a crate that names every
//! Rust crate of a program (RFC 0228). It asks rustc what the program uses, and
//! prints a Rust library with one C function for each function used, and a
//! Proverb package that calls them. `rust_bridge.rs` of the driver runs it.
//!
//! It is linked to rustc's own library, so it is built with the one version of
//! Rust that it works with, and apart from the rest of the compiler.
#![feature(rustc_private)]
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod facts;
mod form;
mod print;
mod show;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use std::path::{Path, PathBuf};
use std::process::{Command, exit};

/// The name of the crate that this program is for. Cargo has it compile others too.
const ASKED: &str = "proverb_rust_names";
/// The crate that the driver makes to ask for sizes.
const SIZES: &str = "proverb_rust_sizes";

struct Ask {
    /// What the program uses, as the driver found it.
    used: facts::Used,
    /// Only the sizes of the types that the crate names are asked for.
    sizes: bool,
    /// Where the files are printed.
    to: PathBuf,
}

impl Callbacks for Ask {
    // when rustc has found everything right
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        match self.sizes {
            true => sizes(tcx, &self.to.join("sizes.txt")),
            false => Compilation::Continue,
        }
    }

    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if self.sizes {
            return Compilation::Continue;
        }
        let used = std::mem::take(&mut self.used);
        let names = used.names.clone();
        if !used.count.is_empty() {
            let (mut counts, mut left_out) = (String::new(), String::new());
            for name in &used.count {
                let found = facts::Reader::new(tcx, used.whole(name)).run();
                counts += &format!("{name}\t{}\n", show::count(&found));
                left_out.extend(found.left_out.iter().map(|e| format!("{name}::{e}\n")));
            }
            write(&self.to.join("counts.txt"), &counts);
            write(&self.to.join("left-out.txt"), &left_out);
            return Compilation::Stop;
        }
        let found = facts::Reader::new(tcx, used).run();
        // one line for each error, for the driver to show
        let wrong: String = found.wrong.iter().map(|e| format!("{e}\n")).collect();
        write(&self.to.join("errors.txt"), &wrong);
        if !found.wrong.is_empty() {
            exit(1);
        }
        let left_out: String = found.left_out.iter().map(|e| format!("{e}\n")).collect();
        write(&self.to.join("left-out.txt"), &left_out);
        let (shim, mut files) = print::print(&found);
        if !found.shown.is_empty() || !found.refused.is_empty() || !found.modules.is_empty() {
            write(&self.to.join("show.txt"), &show::text(&found, &files));
            return Compilation::Stop;
        }
        let shim = print::only_here(&shim, &mut files, &names);
        // This crate names each of them as `pub extern crate`, and the library
        // has them under the same names.
        let shim = shim
            .replace("crate::rust_std::", "std::")
            .replace("crate::", "");
        write(&self.to.join("shim/src/lib.rs"), &shim);
        let table = files.remove("generic.txt").unwrap_or_default();
        let table = table
            .replace("crate::rust_std::", "std::")
            .replace("crate::", "");
        write(&self.to.join("generic.txt"), &table);
        for (path, text) in files {
            write(&self.to.join("proverb").join(path), &text);
        }
        Compilation::Continue
    }
}

/// A line for each type alias of the crate: the size and alignment that rustc
/// gives the type, and the alias's name (`rust.generic.sizes`).
fn sizes(tcx: TyCtxt<'_>, to: &Path) -> Compilation {
    let mut text = String::new();
    for child in tcx.module_children_local(rustc_hir::def_id::CRATE_DEF_ID) {
        let rustc_hir::def::Res::Def(rustc_hir::def::DefKind::TyAlias, id) = child.res else {
            continue;
        };
        if !id.is_local() {
            continue;
        }
        let env = rustc_middle::ty::TypingEnv::fully_monomorphized();
        let of = tcx.type_of(id).instantiate_identity().skip_norm_wip();
        let of = tcx.normalize_erasing_regions(env, rustc_middle::ty::Unnormalized::new(of));
        match tcx.layout_of(env.as_query_input(of)) {
            Ok(at) => {
                let (size, align) = (at.size.bytes(), at.align.bytes());
                text += &format!("{size} {align} {}\n", child.ident);
            }
            Err(e) => {
                let why = format!("`{of}` has no size: {e}");
                tcx.dcx().err(why);
                return Compilation::Stop;
            }
        }
    }
    write(to, &text);
    Compilation::Stop
}

fn main() {
    // cargo runs `proverb-rust-bridge rustc <arguments>`
    let args: Vec<String> = std::env::args().collect();
    let Some(rustc) = args.get(1) else {
        eprintln!("the Proverb compiler runs this program");
        exit(2);
    };
    let is = |name| {
        args.windows(2)
            .any(|a| a[0] == "--crate-name" && a[1] == name)
    };
    let sizes = is(SIZES);
    if !sizes && !is(ASKED) {
        let status = Command::new(rustc).args(&args[2..]).status();
        exit(status.ok().and_then(|s| s.code()).unwrap_or(1));
    }
    let folder = |name| PathBuf::from(std::env::var_os(name).expect("the driver sets it"));
    let used = std::fs::read_to_string(folder("PROVERB_BRIDGE_USED")).expect("the driver wrote it");
    let mut ask = Ask {
        used: facts::Used::read(&used),
        sizes,
        to: folder("PROVERB_BRIDGE_TO"),
    };
    let mut to = vec![rustc.clone()];
    to.extend_from_slice(&args[2..]);
    rustc_driver::compiler_entrypoint(&to, &mut ask);
}

/// Leaves a file alone that is already right, so that nothing is built again.
fn write(path: &Path, text: &str) {
    if std::fs::read_to_string(path).is_ok_and(|old| old == text) {
        return;
    }
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// A path that also works in another crate.
#[macro_export]
macro_rules! named {
    ($e:expr) => {
        rustc_middle::ty::print::with_no_trimmed_paths!(
            rustc_middle::ty::print::with_crate_prefix!($e)
        )
    };
}
