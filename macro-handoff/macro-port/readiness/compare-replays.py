"""Compare two archived compiler runs without changing either record."""
import json
from pathlib import Path
import sys
import tarfile


def records(root, group, size):
    hashes = ''.join(line.split()[0] for line in (root / 'identity').read_text().splitlines())
    with tarfile.open(root / 'records.tar.gz', 'r:gz') as archive:
        rows = list(map(json.loads, archive.extractfile(group + '.jsonl')))
    index = {}
    for row in rows:
        name = row['package']
        if name in index or not row['revision'].startswith(root.name) or row['identity'] != hashes:
            raise ValueError(f'{root}/{group}/{name} has duplicate or inconsistent provenance')
        index[name] = (row['sha256'], row['exit'], row['errors'])
    if len(index) != size:
        raise ValueError(f'{root}/{group} has {len(index)} of {size} records')
    return index


def compare(before, after):
    changed = 0
    for group, size in [('original', 204), ('current', 204), ('repairs', 127)]:
        a, b = (records(root, group, size) for root in (before, after))
        if a.keys() != b.keys():
            raise ValueError(f'{group} changed membership')
        for name in sorted(a):
            if a[name] != b[name]:
                print(group, name, a[name], b[name])
                changed += 1
        print(f'{group} compared {size} inputs')
    print(f'{changed} changes to source hashes, exits or diagnostics')
    return int(changed != 0)


if __name__ == '__main__':
    sys.exit(compare(*map(Path, sys.argv[1:])))
