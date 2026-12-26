"""Turn the term file that `cargo xtask diff-library` writes into text, one term a line.

    python3 nodes.py <repository>/compiler/target/proof-library <folder>

`<folder>` gets `std.nodes` and a copy of `std.json`, which the trial reads.
"""
import shutil
import struct
import sys

source, target = sys.argv[1:]
data = open(f"{source}/std.terms", "rb").read()
name_count, byte_count, list_count, item_count, node_count = struct.unpack("<5I", data[:20])
at = 32


def take(size):
    """The next `size` bytes; each part of the file starts at a multiple of 16."""
    global at
    part = data[at : at + size]
    at = (at + size + 15) // 16 * 16
    return part


def words(count):
    return struct.unpack(f"<{count}I", take(4 * count))


def slices(ends, of):
    return [of[start:end] for start, end in zip((0, *ends), ends)]


name_ends = words(name_count)
text = take(byte_count)
list_ends = words(list_count)
items = words(item_count)
nodes = struct.unpack(f"<{4 * node_count}I", data[at : at + 16 * node_count])
# a name may hold spaces, and a space separates the words of a line
names = [name.decode().replace(" ", "\x01") for name in slices(name_ends, text)]
lists = [" ".join(map(str, levels)) for levels in slices(list_ends, items)]

with open(f"{target}/std.nodes", "w") as out:
    for i in range(node_count):
        kind, x, y, z = nodes[4 * i : 4 * i + 4]
        if kind == 1:
            line = f"S {x}"
        elif kind == 2:
            line = f"B {x}"
        elif kind == 3:
            line = f"C {names[x]} {lists[y]}".rstrip(" ")
        elif kind in (4, 5, 6):
            line = f"{'ALP'[kind - 4]} {x} {y}"
        elif kind == 7:
            line = f"E {x} {y} {z}"
        elif kind == 8:
            line = f"N {names[x]}"
        else:
            line = "X"
        print(line, file=out)
shutil.copy(f"{source}/std.json", target)
