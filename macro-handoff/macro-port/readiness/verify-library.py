"""Catch stale embedded libraries when switching between compiler worktrees."""
import mmap
from pathlib import Path
import sys

def verify(executable, checkout):
    with executable.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as binary:
        for source in (
            "foundation/cmp/mod.prvb",
            "std/clone.prvb",
            "foundation/mem/mod.prvb",
            "std/mem.prvb",
            "std/cmp.prvb",
        ):
            data = (checkout / source).read_bytes()
            if not data or binary.find(data) < 0:
                raise SystemExit(f"Driver is missing {checkout / source}. Rebuild the embedded library.")
        # The trial appends declarations, so finding only the original
        # source prefix does not establish which library was compiled.
        cmp = (checkout / "foundation/cmp/mod.prvb").read_bytes()
        clone = (checkout / "std/clone.prvb").read_bytes()
        for marker in (b"derive PartialEq using attach;", b"derive Clone using clone_record;"):
            if (marker in cmp or marker in clone) != (binary.find(marker) >= 0):
                raise SystemExit(f"Unexpected declaration in {executable} for {checkout}")

if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
