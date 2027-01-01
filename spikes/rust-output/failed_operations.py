"""Link the printed or_abort helper to three fallible operations in an unwind host."""
from trials import WORK, run, write
from signal import SIGABRT

d = WORK/"failed-operations"
write(d/"runtime.rs", (WORK/"out/leveldb/runtime.rs").read_text())
write(d/"probe.rs", """
mod runtime;
use runtime::or_abort;

fn main() {
    let kind = std::env::args().nth(1).unwrap();
    let result = std::panic::catch_unwind(|| match kind.as_str() {
        "overflow" => or_abort(Vec::<u8>::new().try_reserve(usize::MAX)),
        "borrow" => {
            let cell = std::cell::RefCell::new(7);
            let _read = cell.borrow();
            let _write = or_abort(cell.try_borrow_mut());
        }
        "explicit" => or_abort(Err::<(), _>("failure")),
        "wrong" => drop(Vec::<u8>::with_capacity(usize::MAX)),
        "healthy" => or_abort(Vec::<u8>::new().try_reserve(1)),
        _ => unreachable!(),
    });
    println!("caught={}", result.is_err());
}
""")
for profile in ([], ["-O"]):
    run("rustc","--edition=2024","-Cpanic=unwind","-Dwarnings",*profile,"probe.rs","-o","probe",cwd=d)
    for case in ("healthy", "overflow", "borrow", "explicit", "wrong"):
        p = run(d/"probe", case, ok=False)
        if case in ("healthy","wrong"):
            expected = "caught=true" if case=="wrong" else "caught=false"
            assert p.returncode==0 and expected in p.stdout, p.stdout
        else:
            assert p.returncode == -SIGABRT and "caught=" not in p.stdout, p.stdout
        print(profile,case,p.returncode,p.stdout.splitlines()[-1:] or "no catch")
