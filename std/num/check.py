"""Compare the embedded standard library with Rust on the host target."""
import ast
import os
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
DRIVER = Path(os.environ.get("PROVERB", ROOT / "compiler/target/debug/proverb")).resolve()


def reference(module, work):
    binary = work / module
    run(["rustc", ROOT / f"std/{module}/reference.rs", "-o", binary], check=True)
    return check_output([binary], text=True).strip()


def parser_cases(lines):
    yield """use std::num::IntErrorKind;
fn error(e: IntErrorKind) -> u32 {
    match e {
        IntErrorKind::Empty => 1u32,
        IntErrorKind::InvalidDigit => 2u32,
        IntErrorKind::PosOverflow => 3u32,
        IntErrorKind::NegOverflow => 4u32,
        IntErrorKind::Zero => 5u32,
        IntErrorKind::InvalidRadix => 6u32,
    }
}"""
    errors = ["Empty", "InvalidDigit", "PosOverflow", "NegOverflow", "Zero", "InvalidRadix"]
    names = []
    for index, line in enumerate(lines, 1):
        ty, radix, rest = line.split(" ", 2)
        data, expected = rest.rsplit(" ", 1)
        values = ast.literal_eval(data)
        if not names or names[-1] != ty:
            if names:
                yield "0u32 }"
            yield f"fn test_{ty}() -> u32 {{"
            names.append(ty)
        arr = ", ".join(f"{b}u8" for b in values or [0])
        view = f"&a{index}[..]" if values else f"&a{index}[0..0]"
        call = (f"{ty}::from_ascii({view})" if radix == "10"
                else f"{ty}::from_ascii_radix({view}, {radix}u8)")
        if expected in errors:
            ok, err = "false", f"error(e) == {errors.index(expected)+1}u32"
        else:
            ok, err = f"n == {expected}{ty}", "false"
        yield f"let a{index} = [{arr}];"
        yield (f"let got{index} = match {call} {{ Ok({'n' if ok != 'false' else '_n'}) => {ok}, "
               f"Err({'e' if err != 'false' else '_e'}) => {err}, }};")
        yield f"if !got{index} {{return {(index-1)%255+1}u32;}}"
    yield "0u32 }"
    yield "fn main() -> u32 {"
    for name in names:
        yield f"let c{name} = test_{name}(); if c{name} != 0u32 {{return c{name};}}"
    yield "0u32 }"


def verify(work, name, program):
    path = work / f"{name}.prvb"
    path.write_text(program)
    for profile in ("dev", "release"):
        run([DRIVER, "run", "--profile", profile, path], cwd=work, check=True, timeout=150)


def reject(work, name, source):
    path = work / f"{name}.prvb"
    path.write_text(source)
    result = run([DRIVER, "check", path], cwd=work, text=True, capture_output=True)
    if result.returncode == 0 or "error[P0312]" not in result.stderr:
        raise AssertionError(f"{name} did not fail its proof obligation: {result.stderr}")


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    ascii_source = (ROOT / "std/ascii/parity.prvb.in").read_text()
    verify(work, "bytes", ascii_source.replace("EXPECTED", reference("ascii", work)))
    verify(work, "edges", (ROOT / "std/ascii/edges.prvb.in").read_text())
    reject(work, "zero", "use std::num::NonZeroU8; fn bad() -> NonZeroU8 { NonZeroU8::from_nonzero(0u8) }")
    reject(work, "non_ascii", "use std::ascii::Char; fn bad() -> Char { Char::from_ascii(128u8) }")
    cases = reference("num", work).splitlines()
    cases[0:0] = ["u8 1 [] InvalidRadix", "u8 37 [49] InvalidRadix"]
    verify(work, "numbers", "\n".join(parser_cases(cases)))
    print(f"256 bytes, 65536 byte pairs, {len(cases)} parses passed in both profiles")
