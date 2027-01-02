#!/usr/bin/env python3
"""Takes out one check at a time from the Proverb files and makes sure that the
compiler then refuses them.

    PROVERB=<compiler> compare/rejected.py
"""

import os
import pathlib
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent.parent / "leveldb"

# (file, what the check is for, the text, what replaces it)
CASES = [
    ("util/hash.prvb", "read a word with three bytes left",
     "if left < 4 {", "if left < 3 {"),
    ("util/crc32c.prvb", "use a lookup table that is too short",
     "if t.len() < 1280 {", "if t.len() < 1024 {"),
    ("util/coding.prvb", "read a varint past the end of the buffer",
     "while at < s.len() {\n        if shift > 28", "while at <= s.len() {\n        if shift > 28"),
    ("util/coding.prvb", "write a varint past the end of the buffer",
     "while at < dst.len()", "while at <= dst.len()"),
    ("util/coding.prvb", "hand out a string longer than the input",
     "if left < len {", "if false {"),
    ("util/logging.prvb", "parse a number that does not fit in 64 bits",
     "if tens > 0xffffffffffffffff - digit {", "if false {"),
    ("util/logging.prvb", "write an escaped byte past the end",
     "let last = end - 4;", "let last = end - 3;"),
    ("db/dbformat.prvb", "split a key that is shorter than eight bytes",
     "if n < 8 {", "if n < 7 {"),
    ("util/comparator.prvb", "compare past the end of the shorter key",
     "if i >= limit.len() {", "if false {"),
    ("util/bloom.prvb", "test a filter that has no bits",
     "if len < 2 {", "if len < 1 {"),
    ("table/filter_block.prvb", "trust the number of filters from C++",
     "if i > most {", "if false {"),
    ("table/filter_block.prvb", "trust where a filter ends",
     "if end <= shape.offsets {", "if true {"),
    ("table/block.prvb", "trust the number of restart points",
     "if index > most {", "if false {"),
    ("table/block.prvb", "trust the length of a value",
     "if after < value_len {", "if false {"),
    ("table/format.prvb", "add five to the size of a block",
     "if size > 0xfffffffffffffffa {", "if false {"),
    ("db/write_batch.prvb", "trust the length of a key in a batch",
     "if !key.ok {", "if false {"),
    ("db/write_batch.prvb", "trust the length of a value in a batch",
     "if !value.ok {", "if false {"),
    ("db/log_reader.prvb", "trust the length of a record in a log",
     "if end > s.len() {", "if false {"),
    ("db/log_writer.prvb", "start a record where its header does not fit",
     "if left_over >= HEADER {", "if left_over > 0 {"),
    ("db/log_writer.prvb", "write a piece that is longer than the record",
     "let n = least(left, room);", "let n = room;"),
    ("db/log_writer.prvb", "write a length that needs more than two bytes",
     "const BLOCK: usize = 32768;", "const BLOCK: usize = 131072;"),
    ("db/filename.prvb", "read a name past its end",
     "if s.len() < with.len() {", "if false {"),
    ("table/filter_block.prvb", "forget to delete the std::string",
     "    cxx_string_free(filters);\n", ""),
    ("table/filter_block.prvb", "delete the std::string twice",
     "    cxx_string_free(filters);\n", "    cxx_string_free(filters);\n" * 2),
    ("table/block_builder.prvb", "add to the block while its bytes are in use",
     "append(&mut b.last_key, &key);", "append(&mut b.buffer, &b.buffer.as_slice());"),
    ("db/version_picker.prvb", "compare a file at the end of the list",
     "version_compare_largest(&files, mid, &key)",
     "version_compare_largest(&files, count, &key)"),
    ("db/version_picker.prvb", "read the first position past the overlap list",
     "while i < count {\n        if version_compare_lower(&files, &range, i, lower, true) < 0",
     "while i <= count {\n        if version_compare_lower(&files, &range, i, lower, true) < 0"),
    ("db/version_picker.prvb", "treat the no-boundary sentinel as an index",
     "best >= count || version_compare_starts",
     "best > count || version_compare_starts"),
]


def check(directory):
    return subprocess.run([os.environ["PROVERB"], "check", str(directory)],
                          capture_output=True, text=True, stdin=subprocess.DEVNULL)


def attempt(case):
    file, what, old, new = case
    with tempfile.TemporaryDirectory() as tmp:
        copy = pathlib.Path(tmp) / "leveldb"
        shutil.copytree(HERE, copy, ignore=shutil.ignore_patterns("target"))
        text = (copy / file).read_text()
        assert text.count(old) == 1, (file, what, text.count(old))
        (copy / file).write_text(text.replace(old, new))
        run = check(copy)
    first = next((l for l in run.stderr.splitlines() if l.startswith("error")), "accepted")
    # Not proved, or a value that is used wrongly; anything else is a mistake here.
    ok = run.returncode != 0 and any(c in first for c in ("P0312", "P0307", "P0310", "P0311"))
    print(f"{'rejected' if ok else 'PROBLEM ':8}  {file}: {what}\n          {first}")
    return ok


cases = [c for c in CASES if (HERE / c[0]).exists()]
with ThreadPoolExecutor(4) as pool:
    good = sum(pool.map(attempt, cases))
print(f"{good} of {len(cases)} rejected")
raise SystemExit(good != len(cases))
