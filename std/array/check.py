"""Compare checked array traversal with the Rust iterator on all backends."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DRIVER = ROOT / "compiler/target/debug/proverb"
source = (HERE / "array.prvb").read_text()
spec = (ROOT / "spec/array.md").read_text()
declared = "\n".join(re.findall(r"^```\n(.*?)^```", spec, re.M | re.S))


def signatures(text):
    """Keep inherent methods with their receiver, including multiline impls."""
    for block in re.findall(r"^(?:pub fn |pub trait |impl<).*?^}", text, re.M | re.S):
        header, body = block.split("{\n", 1)
        if block.startswith("pub fn"):
            yield header.rstrip()
        elif block.startswith("pub trait"):
            yield block
        else:
            methods = []
            for method in re.finditer(r"^    pub (?:logic )?fn ", body, re.M):
                # The match in a postcondition also has braces.
                depth = 0
                for i in range(method.end(), len(body)):
                    if body[i] == "{" and depth == 0:
                        methods.append(body[method.start():i].rstrip())
                        break
                    depth += (body[i] == "(") - (body[i] == ")")
                else:
                    sys.exit("missing array method body")
            if methods:
                yield header + "{\n" + "\n\n".join(methods) + "\n}"


implemented = "\n".join(signatures(source))
if not declared or declared.split() != implemented.split():
    sys.exit("spec/array.md and std::array signatures differ")

decision = re.compile(r"^pub trait CheckIndex:.*?^}", re.M | re.S)
contract = decision.findall((ROOT / "spec/index.md").read_text())
library = decision.findall((ROOT / "std/slice/slice.prvb").read_text())
if len(contract) != 1 or "".join(contract).split() != "".join(library).split():
    sys.exit("CheckIndex signature differs from spec/index.md")


# The keyed slice projections are implemented in the lifetime module.
projection = re.compile(r"^pub fn (?:project_index|project_range|split_first_or_empty_ref_mut)<.*?(?=\n(?:\n|\{))", re.M | re.S)
expected = projection.findall((ROOT / "spec/lifetime-projections.md").read_text())
actual = projection.findall((ROOT / "std/lifetime.prvb").read_text())
if len(expected) != 3 or sorted(s.split() for s in expected) != sorted(s.split() for s in actual):
    sys.exit("keyed projection signatures differ from spec/lifetime-projections.md")


def group_cases(oracle):
    subprocess.run(["rustc", "--edition=2024", HERE / "groups.rs", "-o", oracle], check=True)
    rows = {}
    for line in subprocess.check_output([oracle], text=True).splitlines():
        name, *args = line.split()
        rows.setdefault(name, []).append(", ".join(args))
    template = (HERE / "groups.prvb.in").read_text()
    methods = ["chunks", "rchunks", "chunks_exact", "rchunks_exact", "split", "rsplit",
               "split_inclusive", "chunk_by", "splitn", "rsplitn"]
    for method in methods:
        fixed = "chunks" in method
        limited = method.endswith("n")
        arg = "n" if fixed else ("Rising {}" if method == "chunk_by" else "Zero {}")
        if limited:
            arg = "n, " + arg
        guard = "if n == 0 { return false; }" if fixed else ""
        if not fixed and not limited:
            guard = "if n != 0 { return false; }"
        source = template.replace("WIDTH_GUARD", guard).replace("SHARED", f"{method}({arg})")
        source = source.replace("EXCLUSIVE", f"{method}_mut({arg})")
        if len(rows[method]) != (84 if fixed or limited else 21):
            sys.exit(f"incomplete Rust oracle for {method}")
        source += "\nfn main() -> u32 {\n"
        for i, args in enumerate(rows[method], 101):
            source += f"    if !check_groups({args}) {{ return {i}; }}\n"
        yield method, source + "    42\n}\n"


def rebind_case(oracle):
    subprocess.run(["rustc", "--edition=2024", HERE / "rebind.rs", "-o", oracle], check=True)
    rows = subprocess.check_output([oracle], text=True).splitlines()
    if len(rows) != 60:
        sys.exit("expected both sides of six cuts at five lengths")
    source = (HERE / "rebind.prvb.in").read_text() + "\nfn main() -> u32 {\n"
    for i, row in enumerate(rows, 101):
        args = ", ".join(row.split())
        source += f"    if !rebind({args}) {{ return {i}; }}\n"
    return source + "    42\n}\n"


with tempfile.TemporaryDirectory() as folder:
    tmp = Path(folder)
    oracle = tmp / "oracle"
    subprocess.run(["rustc", "--edition=2024", HERE / "parity.rs", "-o", oracle], check=True)
    values = subprocess.check_output([oracle], text=True).split()
    program = (HERE / "client.prvb.in").read_text()
    names = ["PAIR_LAST", "TRIPLE_LAST", "SKIPPED", "WRITTEN", "FINAL",
             "FRONT", "BACK", "LEFT", "SUM"]
    for key, value in zip(names, values, strict=True):
        program = program.replace(key, value)
    subprocess.run(["rustc", "--edition=2024", HERE / "references.rs",
                    "-o", oracle], check=True)
    rows = subprocess.check_output([oracle], text=True).splitlines()
    if len(rows) != 15:
        sys.exit("expected every subrange of four elements")
    refs = (HERE / "references.prvb.in").read_text() + "\nfn main() -> u32 {\n"
    for i, row in enumerate(rows, 101):
        args = ", ".join(row.split())
        refs += f"    if !check_case({args}) {{ return {i}; }}\n"
    refs += "    smoke()\n}\n"
    subprocess.run(["rustc", "--edition=2024", HERE / "views.rs", "-o", oracle], check=True)
    rows = subprocess.check_output([oracle], text=True).splitlines()
    if len(rows) != 75:
        sys.exit("expected 15 subranges at five widths")
    views = (HERE / "views.prvb.in").read_text() + "\nfn main() -> u32 {\n"
    for i, row in enumerate(rows, 101):
        args = ", ".join(row.split())
        views += f"    if !views({args}) {{ return {i}; }}\n"
    views += "    retained()\n}\n"
    for name, text in [("remainders", (HERE / "remainders.prvb.in").read_text()),
                       ("rebind", rebind_case(oracle)), *group_cases(oracle),
                       ("references", refs), ("views", views), ("client", program),
                       ("index", (HERE / "index.prvb.in").read_text())]:
        case = tmp / f"{name}.prvb"
        case.write_text(text)
        for backend in sys.argv[1:] or ["c", "cranelift", "llvm"]:
            run = subprocess.run([DRIVER, "run", case, "--backend", backend], cwd=tmp)
            if run.returncode != 42:
                sys.exit(f"{name} on {backend} returned {run.returncode}, expected 42")
    for bad in [
        "use std::lifetime::{RefMut, Alive, Lifetime}; "
        "fn unchanged<k: Lifetime>(s: RefMut<k, [u32]>) -> (x: RefMut<k, [u32]>) "
        "needs(&Alive<k>) gives(@(snap!(x) === snap!(s))) "
        "{ let mut it = s.iter_mut(); let _first = it.next(); it.into_slice() }",
        "use std::lifetime::{Ref, Alive, Lifetime}; "
        "fn original<k: Lifetime>(s: Ref<k, [u32]>) -> (x: Ref<k, [u32]>) "
        "needs(&Alive<k>) gives(@(x === s)) "
        "{ let mut it = s.iter(); let _first = it.next(); it.as_slice() }",
        "use std::lifetime::{Ref, Alive, Lifetime, project_range}; "
        "fn whole<k: Lifetime>(s: Ref<k, [u32]>, end: usize) -> (x: Option<Ref<k, [u32]>>) "
        "needs(&Alive<k>) gives(@(match x { Some(v) => v === s, None => true, })) "
        "{ project_range(s, 0, end) }",
        "use std::lifetime::{Ref, Alive, Lifetime, project_range}; "
        "fn reversed<k: Lifetime>(s: Ref<k, [u32]>) needs(&Alive<k>) "
        "{ let _bad = project_range(s, 2, 1); }",
        "fn premature(s: &mut [u32]) { using s.lend_mut() as r { let it = r.iter_mut(); "
        "let wrong: @(model!(it).source.done === true) = _; } }",
        """use std::lifetime::{Lifetime, Alive};
use std::iter::{Generate, Iterator, Iter};
use std::array::Scoped;
fn unchanged<k: Lifetime, A, F: Generate<Output = A, Needs = Alive<k>>>(
    it: &mut Iter<Scoped<k, A, F>, A>,
) -> (x: Option<A>)
    needs(&Alive<k>)
    gives(@(model!(final!(it)).source === model!(it).source))
{
    it.next()
}""",
        """use std::lifetime::{Lifetime, Alive};
use std::iter::{Generate, Iterator, Iter};
use std::array::Scoped;
fn no_end<k: Lifetime, A, F: Generate<Output = A, Needs = Alive<k>>>(
    it: &mut Iter<Scoped<k, A, F>, A>,
) -> (x: Option<A>)
    needs(&Alive<k>)
    gives(@(model!(final!(it)).source.done === false))
{
    it.next()
}""",
        "use std::lifetime::{Ref, Alive, Lifetime, project_index}; "
        "fn no_miss<k: Lifetime>(s: Ref<k, [u32]>, i: usize) -> (x: Option<Ref<k, u32>>) "
        "needs(&Alive<k>) gives(@(match x { Some(_) => true, None => false, })) "
        "{ project_index(s, i) }",
        "use std::lifetime::{Ref, Alive, Lifetime, project_index}; "
        "fn wrong_value<k: Lifetime>(s: Ref<k, [u32]>, i: usize, other: Ref<k, u32>) -> (x: Option<Ref<k, u32>>) "
        "needs(&Alive<k>) gives(@(match x { Some(v) => v === other, None => true, })) "
        "{ project_index(s, i) }",
        "fn past_end(s: &mut [u32]) { let _rest = &mut advance_mut(&mut s, 1); }",
        "fn wrong(s: &[u32]) { using s.lend() as r { let it = r.iter(); "
        "let _wrong: @(it.source.pos === 1) = _; } }",
        "fn wrong(s: &[u32]) { using s.lend() as r { let mut it = r.iter(); "
        "let _item = it.next(); let _wrong: @(it.source.pos === 0) = _; } }",
        "fn exhausted(s: &[u32]) { let end = &advance(&s, s.len()); "
        "let (_x, _tail) = &next(&end); }",
        "fn wrong(s: &mut [u32]) -> (r: &mut [u32]) "
        "gives(@(final!(s) === s)) { advance_mut(&mut s, 0) }",
        "fn wrong(a: &mut [u32; 2]) -> (s: &mut [u32]) "
        "gives(@(final!(a) === a)) { a.as_mut_slice() }",
        "fn bad(s: &[u32]) { for i in 0usize..s.len() { let _x = s[s.len()]; } }",
        "fn bad(s: &[u32], n: usize) { for i in 0usize..n { let _x = s[i]; } }",
        *[f"fn bad(s: &[u32]) {{ using s.lend() as r {{ let _it = r.{method}(0); }} }}"
          for method in ("windows", "chunks", "rchunks", "chunks_exact", "rchunks_exact")],
        *[f"fn bad(s: &mut [u32]) {{ using s.lend_mut() as r {{ let _it = r.{method}(0); }} }}"
          for method in ("chunks_mut", "rchunks_mut", "chunks_exact_mut", "rchunks_exact_mut")],
        "fn bad(a: &[u32]) { let (x, r) = &next(&a); }",
        "fn bad(a: &mut [u32]) { let (x, r) = &mut next_back_mut(&mut a, 0); }",
        "fn bad(a: &[u32]) { let r = &advance(&a, 1); }",
        "fn bad(a: &mut [u32; 2], i: usize) needs(&()) { "
        "<[u32; 2] as IndexMut<usize>>::index_mut(&mut a, i) = 42; }",
        "fn bad<T: Index<I>, I>(a: &T, i: I) -> &T::Output "
        "needs(&T::Needs, &()) { &a[i] }",
        "fn bad<T: IndexMut<I>, I>(a: &mut T, i: I) -> &mut <T as Index<I>>::Output "
        "needs(&<T as Index<I>>::Needs, &()) { &mut a[i] }",
    ]:
        case.write_text("use std::array::{next, next_back_mut, advance, advance_mut};\n"
                        "use std::ops::{Index, IndexMut};\n" + bad)
        run = subprocess.run([DRIVER, "check", case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "P0312" not in run.stderr + run.stdout:
            sys.exit(f"expected proof rejection for {bad}\n{run.stdout}{run.stderr}")

    # Neither an iterator nor one of its elements may outlive the key.
    for body in [
        "using s.lend() as r { r.iter() }",
        "using s.lend() as r { let it = r.iter(); it.as_slice() }",
        "using s.lend() as r { r.windows(1) }",
        "using s.lend() as r { let mut it = r.chunks(2); it.next() }",
        "using s.lend_mut() as r { r.iter_mut() }",
        "using s.lend_mut() as r { r.iter_mut().into_slice() }",
        "using s.lend_mut() as r { let mut it = r.chunks_mut(1); it.next() }",
        "using s.lend_mut() as r { r.chunks_exact_mut(2).into_remainder() }",
        "using s.lend() as r { let mut it = r.iter(); it.next() }",
        "using s.lend_mut() as r { let mut it = r.iter_mut(); it.next() }",
    ]:
        case.write_text("fn bad(s: &mut [u32]) { let escaped = " + body + "; }")
        run = subprocess.run([DRIVER, "check", case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "P0234" not in run.stdout + run.stderr:
            sys.exit(f"expected lifetime rejection for {body}\n{run.stdout}{run.stderr}")

    # Constructing an exclusive iterator consumes the original handle.
    case.write_text("""
fn bad(s: &mut [u32]) {
    using s.lend_mut() as r {
        let _first = r.iter_mut();
        let _second = r.iter_mut();
    }
}
""")
    run = subprocess.run([DRIVER, "check", case], cwd=tmp,
                         capture_output=True, text=True)
    if run.returncode == 0 or "P0310" not in run.stdout + run.stderr:
        sys.exit(f"expected use after move rejection\n{run.stdout}{run.stderr}")

    # Recovering the suffix consumes the iterator, even before the first step.
    case.write_text("""
fn bad(s: &mut [u32]) {
    using s.lend_mut() as r {
        let it = r.iter_mut();
        let _first = it.into_slice();
        let _second = it.into_slice();
    }
}
""")
    run = subprocess.run([DRIVER, "check", case], cwd=tmp,
                         capture_output=True, text=True)
    if run.returncode == 0 or "P0310" not in run.stdout + run.stderr:
        sys.exit(f"expected consumed iterator rejection\n{run.stdout}{run.stderr}")

    # A real accessor call may do work before returning its loan. A
    # compiler that dispatches brackets by receiver shape alone would
    # silently drop that work. Perturb each implementation in isolation.
    alternate = tmp / "std"
    shutil.copytree(ROOT / "std", alternate, ignore=shutil.ignore_patterns("target"))
    module = alternate / "slice/slice.prvb"
    original = module.read_text()
    slots = list(re.finditer(r"let slot = &(?:mut )?self\.project_element\(i\);", original))
    for match, receiver in zip(slots, ["&[u32]", "&mut [u32]", "&[u32; 1]", "&mut [u32; 1]"], strict=True):
        at = match.start()
        module.write_text(original[:at] + "let extra = self.len();\n        " + original[at:])
        body = "a[0] = 42;" if "mut" in receiver else "let x = a[0];"
        case.write_text(f"fn probe(a: {receiver}) needs(@(0 < a.len())) {{ {body} }}")
        run = subprocess.run([DRIVER, "elab", "--std", alternate, case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "without an exact element projection" not in run.stderr + run.stdout:
            sys.exit(f"expected projection rejection for {receiver}\n{run.stdout}{run.stderr}")
    module.write_text(original)
    lifetime = alternate / "lifetime.prvb"
    original = lifetime.read_text()
    # Erased facts can explain a projection on either side of the bound
    # check. A runtime binding still falls outside the projection rule.
    explained = """
pub fn explained<k: Lifetime, T: ?Discard>(
    parent: Ref<k, [T]>,
    i: usize,
) -> Option<Ref<k, T>>
    needs(&Alive<k>)
{
    let s = &parent.deref();
    let _opened: @(s === parent) = _;
    if i >= s.len() { return None; }
    let _bound: @(i < s.len()) = _;
    using s[i].lend() as r {
        let _same: @(r === s[i]) = _;
        Some(Ref { pointer: r.pointer, captured: r.captured })
    }
}
"""
    guarded = """
pub fn guarded_cut<k: Lifetime, T: ?Discard>(
    mut parent: RefMut<k, [T]>, mid: usize,
) -> Result<(RefMut<k, [T]>, RefMut<k, [T]>), RefMut<k, [T]>>
    needs(&Alive<k>)
{
    {
        let s = &mut parent.deref_mut();
        if mid <= s.len() {
            let (x, xs) = &mut split_at_mut(&mut s, mid);
            using x.lend_mut() as a {
                using xs.lend_mut() as b {
                    return Ok((RefMut { pointer: a.pointer }, RefMut { pointer: b.pointer }))
                }
            }
        }
    }
    Err(parent)
}
"""
    lifetime.write_text(original + explained + guarded)
    case.write_text("fn probe() {}")
    subprocess.run([DRIVER, "elab", "--std", alternate, case], cwd=tmp, check=True,
                   stdout=subprocess.DEVNULL)
    runtime = explained.replace("let _bound:", "let _size = s.len(); let _bound:")
    # Invalid constructors are well typed at the representation level.
    # Check that the key and exclusive origin are independently enforced.
    # The two outputs have identical types. Substituting the same
    # subloan twice must fail even when the cut itself is proved valid.
    cut = original[original.index("pub fn split_at_ref_mut"):]
    duplicate = cut.replace("split_at_ref_mut", "duplicate_cut").replace(
        "pointer: b.pointer", "pointer: a.pointer")
    if "pointer: b.pointer" not in cut:
        sys.exit("missing cut projection for the duplicate-loan check")
    for forged in [
        runtime,
        duplicate,
        guarded.replace("pointer: b.pointer", "pointer: a.pointer"),
        guarded.replace("return Ok((", "let _held: (RefMut<k, [T]>, RefMut<k, [T]>) = (").replace("b.pointer }))", "b.pointer });"),
        """
pub fn wrong_key<k: Lifetime, j: Lifetime, T>(parent: Ref<k, [T]>, i: usize) -> Option<Ref<j, T>>
    needs(&Alive<k>)
{
    let s = &parent.deref();
    if i >= s.len() { return None; }
    using s[i].lend() as r {
        Some(Ref { pointer: r.pointer, captured: r.captured })
    }
}
""",
        """
pub fn duplicate<k: Lifetime, T>(mut parent: RefMut<k, [T]>) -> Option<(RefMut<k, T>, RefMut<k, T>)>
    needs(&Alive<k>)
{
    let s = &mut parent.deref_mut();
    if s.len() == 0 { return None; }
    let (x, xs) = &mut split_first_mut(&mut s);
    using x.lend_mut() as a {
        using xs.lend_mut() as b {
            Some((RefMut { pointer: a.pointer }, RefMut { pointer: a.pointer }))
        }
    }
}
""",
    ]:
        lifetime.write_text(original + forged)
        case.write_text("fn probe() {}")
        run = subprocess.run([DRIVER, "elab", "--std", alternate, case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "without a checked projection" not in run.stderr + run.stdout:
            sys.exit(f"expected reference projection rejection\n{run.stdout}{run.stderr}")
print("Array signatures, Rust traversal and proof rejections passed")
