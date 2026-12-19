"""Corrupt exactly one argument in each of two otherwise valid programs."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
for name, lemma, old, new in [
    ('linear12-40', 'Nat.le_trans', '"x":"x0"', '"x":"x1"'),
    ('cuts4-16', 'Lin.tighten', '"value":"2"', '"value":"1"'),
]:
    original = (root / 'export' / (name + '.json')).read_text()
    start = original.rindex('"' + lemma + '"')
    pos = original.index(old, start)
    assert pos - start < 500
    (root / ('bad-' + name + '.json')).write_text(
        original[:pos] + new + original[pos + len(old):])
