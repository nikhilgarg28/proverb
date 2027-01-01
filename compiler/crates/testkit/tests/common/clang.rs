//! C for a target other than this machine.

/// What clang writes to its output, with `flags`, for the C program `c` on
/// `triple`, or its errors. Clang compiles for every target and has the
/// headers that belong to the compiler; the C library's are declared here,
/// since a machine has only its own.
pub fn compile(triple: &str, flags: &[&str], c: &str) -> Result<String, String> {
    use std::io::Write;
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("sys")).unwrap();
    for (name, text) in [
        (
            "stdlib.h",
            "#include <stddef.h>\nvoid *malloc(size_t); void *aligned_alloc(size_t, size_t); void free(void *);\n_Noreturn void abort(void); _Noreturn void exit(int);\n",
        ),
        (
            "string.h",
            "#include <stddef.h>\nvoid *memcpy(void *, const void *, size_t); void *memmove(void *, const void *, size_t);\nvoid *memset(void *, int, size_t); int memcmp(const void *, const void *, size_t);\n",
        ),
        (
            "stdio.h",
            "typedef struct file FILE; extern FILE *stderr;\nint fprintf(FILE *, const char *, ...); int fputs(const char *, FILE *); int fputc(int, FILE *);\n",
        ),
        ("sys/syscall.h", "#define SYS_futex 240\n"),
        (
            "windows.h",
            "typedef unsigned long DWORD; typedef int BOOL;\n#define INFINITE 0xffffffff\nBOOL WaitOnAddress(volatile void *, void *, size_t, DWORD);\nvoid WakeByAddressSingle(void *); void WakeByAddressAll(void *);\n",
        ),
    ] {
        std::fs::write(dir.path().join(name), text).unwrap();
    }
    let mut child = std::process::Command::new("clang")
        .args(["-std=c11", "-ffreestanding", "-nostdlibinc"])
        // Apple's clang lays out some types for other systems as clang 7 did.
        .arg("-fclang-abi-compat=latest")
        .args(flags)
        .arg(format!("--target={triple}"))
        .arg("-I")
        .arg(dir.path())
        .args(["-x", "c", "-", "-o", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("clang compiles C for other targets");
    child.stdin.take().unwrap().write_all(c.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    match out.status.success() {
        true => Ok(String::from_utf8_lossy(&out.stdout).into_owned()),
        false => Err(String::from_utf8_lossy(&out.stderr).into_owned()),
    }
}
