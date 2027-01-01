"""Test the coordinator's adapter against the existing C header."""
from trials import HERE, WORK, run, write, proverb
from signal import SIGABRT
d = WORK/"cabi"
src = HERE/"cabi"
pkg = d/"sum"
write(pkg/"Proverb.toml", '[package]\nname="sum"\nversion="0.1.0"\n')
write(pkg/"src/lib.prvb", (src/"input.prvb").read_text())
proverb("build",pkg,"--offline","--emit","header","-o",d/"api.h")
print([s for s in (d/"api.h").read_text().splitlines() if "sum_bytes" in s])
c = (src/"m.c").read_text().splitlines()
write(d/"caller.c","\n".join('#include "api.h"' if s.startswith("uint32_t sum_bytes(") else s for s in c)+"\n")
rust = ["rustc","--edition=2024","--crate-type=staticlib","--crate-name=sum","-Cpanic=unwind","-Dwarnings"]
for flag in (False,True):
    lib = d/"libsum.a"
    run(*rust,*(["--cfg",'feature="c-api"'] if flag else []),src/"lib.rs","-o",lib)
    result = run("cc","-std=c11","caller.c","libsum.a","-o","host",cwd=d,ok=False)
    if flag:
        assert result.returncode==0, result.stdout
        answer = run(d/"host").stdout.strip()
        assert answer == "16 7", answer
        print("on", answer)
    else:
        assert result.returncode!=0 and "sum_bytes" in result.stdout,result.stdout
        print("off: no sum_bytes")
# Replace the function body, keeping its exported ABI. Rust cannot unwind
# across extern "C" even in a build that permits unwinding elsewhere.
body = (src/"lib.rs").read_text().replace(
    "data.iter().fold(seed, |h, b| h.wrapping_add(*b as u32))",
    'let _ = (data, seed); panic!("boom")')
write(d/"bad.rs",body)
run(*rust,"--cfg",'feature="c-api"',d/"bad.rs","-o",d/"libsum.a")
run("cc","-std=c11","caller.c","libsum.a","-o","host",cwd=d)
failed=run(d/"host",ok=False)
assert failed.returncode==-SIGABRT and "boom" in failed.stdout,failed.stdout
print("panic in C call",failed.returncode)
