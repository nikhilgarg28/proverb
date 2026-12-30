//! `packages/mimalloc` and `packages/jemalloc`: std's containers over C
//! allocators from outside std, on every backend.
//!
//! The C libraries here are stand-ins with the real functions' declarations,
//! so that the test needs neither installed. Each ends the program with 99
//! where a block is misaligned, is given back to the wrong library or is
//! never given back.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "common/workspace.rs"]
mod workspace;

use std::{fs, path::Path, process::Command};
use workspace::Workspace;

/// What both stand-ins do: a block starts after a header that names its
/// library, at the alignment asked for.
const BLOCKS: &str = r#"
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

static size_t live, widest;

static void at_end(void) {
    if (live != 0 || widest != 128) _exit(99);
}

static void *take(size_t size, size_t align) {
    if (widest == 0) atexit(at_end);
    if (align > widest) widest = align;
    size_t before = align < 16 ? 16 : align;
    char *start = aligned_alloc(before, (before + size + before - 1) / before * before);
    if (!start) return NULL;
    char *block = start + before;
    ((void **)block)[-1] = start;
    ((void **)block)[-2] = &live;
    live += 1;
    return block;
}

static void give(void *block) {
    if (((void **)block)[-2] != &live) _exit(99);
    live -= 1;
    free(((void **)block)[-1]);
}
"#;

const MIMALLOC: (&str, &str) = (
    "#include <stddef.h>\n\
     void *mi_malloc_aligned(size_t size, size_t alignment);\n\
     void mi_free(void *p);\n",
    "void *mi_malloc_aligned(size_t size, size_t alignment) { return take(size, alignment); }\n\
     void mi_free(void *p) { give(p); }\n",
);

// The low bits of the flags are the alignment's exponent.
const JEMALLOC: (&str, &str) = (
    "#include <stddef.h>\n\
     void *mallocx(size_t size, int flags);\n\
     void dallocx(void *ptr, int flags);\n",
    "void *mallocx(size_t size, int flags) { return take(size, (size_t)1 << (flags & 63)); }\n\
     void dallocx(void *ptr, int flags) { (void)flags; give(ptr); }\n",
);

const PROGRAM: &str = r#"
use jemalloc::Jemalloc;
use mimalloc::Mimalloc;
use std::alloc::Allocator;
use std::boxed::Box;
use std::perm::{Abort, Heap};
use std::vec::Vec;

#[repr(align(128))]
struct Wide {
    value: u32,
}

fn total<A: ?Discard + Allocator>() -> u32 needs(&Heap, &Abort, &mut A, &A::Needs, &mut A::NeedsMut) {
    let mut v: Vec<u32, A> = Vec::new();
    v.push(3).or_abort();
    v.push(4).or_abort();
    v.push(5).or_abort();
    v.push(6).or_abort();
    v.push(1).or_abort();
    let mut n: u32 = 0;
    while let Some(x) = v.pop() {
        n = n.wrapping_add(x);
    }
    v.clear();
    v.deinit();
    let b: Box<Wide, A> = Box::new(Wide { value: 2 }).or_abort();
    n.wrapping_add(b.into_inner().value)
}

fn main() -> u32 needs(Heap, Abort) {
    total<Mimalloc>().wrapping_add(total<Jemalloc>())
}
"#;

fn success(command: &mut Command) {
    let out = command.output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let to = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy(&entry.path(), &to);
        } else {
            fs::copy(entry.path(), to).unwrap();
        }
    }
}

/// The two packages, a program that uses both, and the stand-ins built as
/// `lib<name>.a` in `native/`.
fn workspace() -> Workspace {
    let w = Workspace::new();
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../packages");
    fs::create_dir_all(w.0.join("native/jemalloc")).unwrap();
    fs::create_dir_all(w.0.join("app/src")).unwrap();
    for (name, header, (declared, defined)) in [
        ("mimalloc", "mimalloc.h", MIMALLOC),
        ("jemalloc", "jemalloc/jemalloc.h", JEMALLOC),
    ] {
        copy(&packages.join(name), &w.0.join(name));
        w.write(&format!("native/{header}"), declared);
        w.write(
            &format!("native/{name}.c"),
            format!("#include \"{header}\"\n{BLOCKS}{defined}"),
        );
        let native = w.0.join("native");
        success(Command::new("cc").current_dir(&native).args([
            "-c",
            &format!("{name}.c"),
            "-o",
            &format!("{name}.o"),
        ]));
        success(Command::new("ar").current_dir(&native).args([
            "rcs",
            &format!("lib{name}.a"),
            &format!("{name}.o"),
        ]));
    }
    w.write(
        "app/Proverb.toml",
        "[package]\nname = \"app\"\n[dependencies]\n\
         mimalloc = { path = \"../mimalloc\", trusted = \"*\" }\n\
         jemalloc = { path = \"../jemalloc\", trusted = \"*\" }\n",
    );
    w.write("app/src/main.prvb", PROGRAM);
    w
}

#[test]
fn containers_take_and_return_blocks_of_both_allocators() {
    let w = workspace();
    for backend in ["c", "cranelift", "llvm"] {
        for profile in ["dev", "release"] {
            let args = ["run", "app", "--backend", backend, "--profile", profile];
            let out = w
                .command(&args)
                .env("LIBRARY_PATH", w.0.join("native"))
                .env("CPATH", w.0.join("native"))
                .output()
                .unwrap();
            assert_eq!(
                out.status.code(),
                Some(42),
                "{args:?}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}
