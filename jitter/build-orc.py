"""Package the LLVM 19 subset used by Jitter on Linux x86-64."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--llvm-config", default="llvm-config-19")
    args = parser.parse_args()

    def llvm(*flags):
        return subprocess.check_output([args.llvm_config, *flags], text=True).strip()

    if not llvm("--version").startswith("19."):
        parser.error("expected LLVM 19")
    # Keep the Rust bindings as the sole list of exports. Each symbol must
    # pull in its defining archive member even with section GC enabled.
    source = Path(__file__).parent / "src/orc/api.rs"
    api = source.read_text().split("bindings! {", 1)[1]
    symbols = re.findall(r"^\s*(LLVM\w+)\s*\(", api, re.MULTILINE)
    if not symbols or len(symbols) != api.count("->"):
        raise ValueError("cannot enumerate Jitter's LLVM bindings")

    archives = llvm("--link-static", "--libfiles", "orcjit", "native").split()
    args.directory.mkdir(parents=True, exist_ok=True)
    output = args.directory / "libjitter-orc-19.so"
    with tempfile.TemporaryDirectory(dir=args.directory) as temp:
        script = Path(temp) / "exports"
        script.write_text("{ global: " + "; ".join(symbols) + "; local: *; };")
        library = Path(temp) / output.name
        subprocess.run([
            os.environ.get("CXX", "c++"), "-shared", "-s", "-o", library,
            "-Wl,-z,defs,--gc-sections", f"-Wl,--version-script={script}",
            *(f"-Wl,--require-defined={name}" for name in symbols),
            "-Wl,--start-group", *archives, "-Wl,--end-group",
            "-lz", "-lzstd", "-lm", "-ldl", "-pthread",
        ], check=True)
        table = subprocess.check_output(
            ["nm", "-D", "--defined-only", "--format=just-symbols", library], text=True
        )
        if set(table.splitlines()) != set(symbols):
            raise ValueError("runtime exports differ from Jitter bindings")
        library.replace(output)
    print(output)


if __name__ == "__main__":
    main()
