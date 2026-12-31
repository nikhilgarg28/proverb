#!/usr/bin/env python3
"""Prepares a copy of `compiler/crates/unify` for `flow.prvb`.

The generated file replaces `flow.rs`, so its tests move to a file of their
own. The old module stays as `flow_before.rs`, for `flow_compare.rs`."""
import shutil, sys
from pathlib import Path

HERE = Path(__file__).parent
src = Path(sys.argv[1]) / "src"
code, tests = (src / "flow.rs").read_text().split("#[cfg(test)]\nmod tests {\n")
tests = tests.rstrip().removesuffix("}").replace("use super::*;", "use crate::flow::*;")
(src / "flow_tests.rs").write_text(tests)
(src / "flow_before.rs").write_text(code)
for name in ("flow_rust.rs", "flow_compare.rs"):
    shutil.copy(HERE / name, src)
with open(src / "lib.rs", "a") as f:
    f.write("pub mod flow_rust;\n")
    for name in ("flow_before", "flow_compare", "flow_tests"):
        f.write(f"#[cfg(test)]\nmod {name};\n")
