import os
import pathlib
import subprocess

compiler = pathlib.Path("compiler")
backend = compiler / "crates/backend_c/src"
tests = [
    ("names.rs", "!name.ends_with(\"_t\")", "!name.ends_with(\"_t\")", "names"),
    ("emit.rs", "if inner.id == id &&", "if true &&", "loop target"),
    ("emit.rs", "format!(\"((uint{bits}_t)((uintmax_t)({x}) {op} (uintmax_t)({y})))\")",
     "format!(\"((uint{bits}_t)({x} {op} {y}))\")", "small unsigned promotion"),
]
environment = dict(os.environ, PROVERB_DAEMON_IDLE="0")
for filename, old, new, label in tests:
    path = backend / filename
    original = path.read_text()
    if label == "names":
        expected = "&& !["
        text = original.replace("&& proverb_codegen::c_identifier(name)", "&& true", 1)
        assert expected in text
    else:
        assert old in original
        text = original.replace(old, new, 1)
    path.write_text(text)
    try:
        result = subprocess.run(
            ["cargo", "test", "-p", "proverb-testkit", "--test", "byte_forms", "readable_c"],
            cwd=compiler, env=environment, capture_output=True, text=True,
        )
        print(f"Mutation {label} returned {result.returncode}", flush=True)
        print(result.stdout[:5000], result.stderr[-2500:], flush=True)
        if "test result: FAILED" not in result.stdout:
            raise SystemExit(f"mutation {label} did not cause a test assertion to fail")
    finally:
        path.write_text(original)
