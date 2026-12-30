//! A stack overflow faults on the guard page, however large the frame.
//!
//! A function that recurses without end runs on a small stack with one guard
//! page below it, and with ordinary writable memory below that page. A frame
//! larger than the page can step over it, and then the program writes to that
//! memory without a fault.
#![cfg(any(target_os = "linux", target_os = "macos"))]
use proverb_codegen::c_call::Convention;
use proverb_erase::*;
use proverb_testkit::run_c_with_objects;

/// `descend(more)` has a local array of `bytes` bytes and passes its address to
/// the C function `visit`. If `more`, it calls itself and then `visit` again,
/// which keeps the frame alive during the recursion.
fn program(bytes: u64) -> Program {
    let [byte, unit, frame, frame_ptr, byte_ptr, boolean] = [0, 1, 2, 3, 4, 5].map(TypeId);
    let local = |i| Place::local(LocalId(i));
    let read = |i| Operand::Read(local(i));
    let visit = || Stmt::Assign(local(3), Value::Call(0, vec![Arg::Value(read(2))]));
    let function =
        |name: &str, linkage, locals: &[(&str, TypeId)], statements: Vec<Stmt>| Function {
            name: name.into(),
            linkage,
            params: vec![Param {
                local: LocalId(0),
                mode: Mode::Value,
                limits: None,
                apart: true,
            }],
            result: unit,
            locals: locals
                .iter()
                .map(|&(name, ty)| Local {
                    name: name.into(),
                    ty,
                })
                .collect(),
            body: statements.len().checked_sub(1).map(StmtId),
            statements,
        };
    let locals = [
        ("more", boolean),
        ("frame", frame),
        ("address", byte_ptr),
        ("done", unit),
        ("frame_address", frame_ptr),
    ];
    let again = Value::Call(1, vec![Arg::Value(read(0))]);
    let statements = vec![
        Stmt::Assign(local(4), Value::Address(local(1))),
        Stmt::Assign(local(2), Value::PointerCast(read(4), byte_ptr)),
        visit(),
        Stmt::Assign(local(3), again),
        visit(),
        Stmt::Block(vec![StmtId(3), StmtId(4)]),
        Stmt::Block(vec![]),
        Stmt::If(read(0), StmtId(5), StmtId(6)),
        Stmt::Return(Operand::Unit),
        Stmt::Block([0, 1, 2, 7, 8].map(StmtId).into()),
    ];
    Program {
        types: vec![
            Type::Integer {
                bits: 8,
                signed: false,
            },
            Type::Unit,
            Type::Array(byte, bytes),
            Type::Pointer(frame),
            Type::Pointer(byte),
            Type::Bool,
            Type::U32,
        ],
        functions: vec![
            function("visit", Linkage::Internal, &[("frame", byte_ptr)], vec![]),
            function(
                "descend",
                Linkage::Export("descend".into()),
                &locals,
                statements,
            ),
        ]
        .into(),
        ..Program::default()
    }
}

/// Calls `descend` on a thread with its own small stack and prints where it
/// stopped.
const HARNESS: &str = r#"
enum { BELOW = 4 << 20, STACK = 256 << 10 };
static unsigned char *below, *guard;
static size_t page;
static void stop(const char *message) {
    (void)!write(1, message, strlen(message));
    _exit(0);
}
static void fault(int signal, siginfo_t *info, void *context) {
    (void)signal, (void)context;
    unsigned char *at = info->si_addr;
    for (size_t i = 0; i < BELOW; i++)
        if (below[i]) stop("wrote below the guard page");
    stop(at >= guard && at < guard + page ? "guard page" : "fault elsewhere");
}
static volatile uintptr_t visited;
void visit(unsigned char *frame) {
    // The frame escapes, so that no compiler removes it.
    visited = (uintptr_t)frame;
    if (frame < guard) stop("stepped over the guard page");
}
static void *start(void *none) {
    static unsigned char alternate[1 << 16];
    stack_t handler = { .ss_sp = alternate, .ss_size = sizeof alternate };
    if (sigaltstack(&handler, NULL)) stop("no stack for the handler");
    descend(true);
    return none;
}
int main(void) {
    page = (size_t)sysconf(_SC_PAGESIZE);
    below = mmap(NULL, BELOW + page + STACK, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (below == MAP_FAILED) return 1;
    guard = below + BELOW;
    if (mprotect(guard, page, PROT_NONE)) return 2;
    struct sigaction action = { .sa_flags = SA_SIGINFO | SA_ONSTACK };
    action.sa_sigaction = fault;
    // Linux reports the access as the one, and macOS as the other.
    if (sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) return 3;
    pthread_attr_t own;
    pthread_t thread;
    if (pthread_attr_init(&own) || pthread_attr_setstack(&own, guard + page, STACK)) return 4;
    if (pthread_create(&thread, &own, start, NULL)) return 5;
    pthread_join(thread, NULL);
    return 6;
}
"#;
const INCLUDES: &str = "#define _GNU_SOURCE\n#include <pthread.h>\n#include <signal.h>\n#include <string.h>\n#include <sys/mman.h>\n#include <unistd.h>\n";

/// For ARM, GCC takes the guard to be 64 KiB, and clang for macOS has no such
/// check at all.
fn c_compiler_probes_each_page() -> bool {
    cfg!(target_arch = "x86_64") && cfg!(target_os = "linux")
}

#[test]
fn deep_recursion_with_a_large_frame_faults_on_the_guard_page() {
    let mut options = proverb_codegen::Options::default();
    options.bindings.insert(
        "visit".into(),
        proverb_codegen::Binding::External("visit".into()),
    );
    if Convention::host().is_none() {
        return;
    }
    let mut wrong = vec![];
    // Just over a page, a few pages, and more than the whole stack.
    for bytes in [5_000, 20_000, 1 << 20] {
        let ir = program(bytes);
        let header = proverb_backend_c::header(&ir).unwrap();
        let native = format!("{INCLUDES}{header}{HARNESS}");
        let c = proverb_backend_c::emit(&ir, &options).unwrap();
        let c = format!("{INCLUDES}{c}{HARNESS}");
        for optimize in [false, true] {
            let cranelift = proverb_backend_cranelift::NativeOptions {
                optimize,
                retain_ir: false,
            };
            let cranelift = proverb_backend_cranelift::emit(&ir, &options, &cranelift).unwrap();
            let llvm = proverb_backend_llvm::NativeOptions {
                optimize,
                ..Default::default()
            };
            let llvm = proverb_backend_llvm::emit(&ir, &options, &llvm).unwrap();
            for (backend, source, objects) in [
                ("C", &c, vec![]),
                ("Cranelift", &native, vec![&cranelift.object[..]]),
                ("LLVM", &native, vec![&llvm.object[..]]),
            ] {
                if backend == "C" && !c_compiler_probes_each_page() {
                    continue;
                }
                let stopped = run_c_with_objects(source, &objects, optimize, false);
                if stopped.as_deref() != Ok("guard page") {
                    wrong.push(format!(
                        "{backend}, optimized={optimize}, frame of {bytes} bytes: {stopped:?}"
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
