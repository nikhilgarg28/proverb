"""Check both directions against liblz4, including the literal encoder."""

from ctypes import CDLL, create_string_buffer
from ctypes.util import find_library
from pathlib import Path
import random
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parents[1] / "compiler/target/release/proverb"


def inputs():
    rnd = random.Random(42)
    for n in (1, 4, 12, 13, 14, 15, 16, 32, 63, 128, 270):
        yield rnd.randbytes(n)
    for period in (1, 2, 3, 4, 7, 8, 13, 16, 31, 257):
        yield rnd.randbytes(period) * (512 // period + 1)


def array(data):
    return "[" + ", ".join(map(str, data)) + "]"


def literal_cases(lib):
    """Use the format arithmetic independently, then check that liblz4 reads the bytes."""
    rnd = random.Random(123)
    for n in (1, 14, 15, 16, 269, 270, 271, 524, 525, 526):
        data = rnd.randbytes(n)
        if n < 15:
            encoder = "encode_short"
            encoded = bytes([n << 4]) + data
        else:
            encoder = "encode_long"
            full, rem = divmod(n - 15, 255)
            encoded = bytes([240]) + bytes([255]) * full + bytes([rem]) + data
        out = create_string_buffer(n)
        size = lib.LZ4_decompress_safe(encoded, out, len(encoded), n)
        if size != n or out.raw != data:
            raise RuntimeError(f"liblz4 failed to recover {n} literal bytes")
        yield f"""
#[test]
fn literal_{n}() needs(Abort) {{
    let data: [u8; {n}] = {array(data)};
    let expected: [u8; {len(encoded)}] = {array(encoded)};
    let mut block = [0u8; {len(encoded)}];
    lz4::api::{encoder}(&data[..], &mut block[..]);
    let mut i = 0usize;
    while i < {len(encoded)} {{
        assert(block[i] == expected[i]);
        i += 1;
    }}
}}
"""


def main():
    lib = CDLL(find_library("lz4") or "liblz4.so.1")
    cases = []
    for i, data in enumerate(inputs()):
        buf = create_string_buffer(lib.LZ4_compressBound(len(data)))
        size = lib.LZ4_compress_default(data, buf, len(data), len(buf))
        if size <= 0:
            raise RuntimeError("liblz4 compression failed")
        cases.append(f"""
#[test]
fn block_{i}() needs(Abort) {{
    let block: [u8; {size}] = {array(buf.raw[:size])};
    let expected: [u8; {len(data)}] = {array(data)};
    let mut page = [0u8; {len(data)}];
    let result = lz4::decode(&block[..], &mut page[..]);
    assert(match result {{ Some(n) => n == {len(data)}, None => false }});
    let mut i = 0usize;
    while i < {len(data)} {{
        assert(page[i] == expected[i]);
        i += 1;
    }}
}}
""")
    cases.extend(literal_cases(lib))
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copy(HERE / "Proverb.toml", root)
        shutil.copytree(HERE / "src", root / "src")
        (root / "tests").mkdir()
        (root / "tests/reference.prvb").write_text("".join(cases))
        subprocess.run(
            [DRIVER, "test", "--manifest-path", root / "Proverb.toml",
             "--test", "reference", "--", "--require-match"],
            check=True,
        )


if __name__ == "__main__":
    main()
