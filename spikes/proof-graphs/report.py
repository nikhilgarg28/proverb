"""Validate the experiment matrix and summarize per-program medians."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

MODES = {
    0: 'baseline', 1: 'reuse', 3: 'build', 4: 'lower', 7: 'build+lower',
    8: 'path', 16: 'cuts', 32: 'lazy', 40: 'lazy path', 63: 'all',
}


def read(paths):
    groups = defaultdict(dict)
    for path in paths:
        with path.open() as f:
            for row in csv.DictReader(f):
                name = row.pop('case')
                mode = int(row.pop('mode'))
                rep = int(row.pop('pass'))
                status = row.pop('status')
                digest = row.pop('hash')
                assert status == ('rejected' if name.startswith('reject') else 'ok')
                assert mode in MODES and rep not in groups[name, mode]
                groups[name, mode][rep] = {k: int(v) for k, v in row.items()}
                groups[name, mode][rep]['hash'] = digest
    return groups


def summarize(paths):
    groups = read(paths)
    for (name, mode), reps in sorted(groups.items()):
        assert set(range(len(reps))) == reps.keys()
        base = groups[name, 0]
        assert base.keys() == reps.keys()
        audit = reps[0]
        if mode in (0, 1, 3, 4, 7):
            assert audit['hash'] == base[0]['hash']
        assert all(r['hash'] == audit['hash'] for r in reps.values())
        assert len(reps) == (2 if name.startswith('reject') else 12)
        if name.startswith('reject'):
            continue
        assert len(reps) > 2
        samples = range(2, len(reps))

        def duration(group, *fields):
            return [sum(group[i][k] for k in fields) for i in samples]

        def ms(*fields):
            return round(median(duration(reps, *fields)) / 1e6, 4)

        ref = duration(base, 'elab', 'fill')
        total = duration(reps, 'elab', 'fill')
        profile = reps[1]
        yield dict(case=name, mode=MODES[mode], runs=len(total),
                   front_ms=ms('front'), elab_ms=ms('elab'), fill_ms=ms('fill'),
                   total_ms=ms('elab', 'fill'), source_ms=ms('front', 'elab', 'fill'),
                   recheck_ms=ms('recheck'), speedup=round(median(ref) / median(total), 3),
                   wins=sum(a < b for a, b in zip(total, ref)),
                   allocations=profile['allocs'], bytes_saved=base[0]['bytes'] - audit['bytes'],
                   **{k: profile[k] for k in ('reuse', 'builder', 'lowered', 'path', 'cut', 'lazy')})


def fixed(path):
    groups = defaultdict(dict)
    with path.open() as f:
        for row in csv.DictReader(f):
            case = row.pop('case')
            mode = int(row.pop('mode'))
            rep = int(row.pop('pass'))
            assert rep not in groups[case, mode]
            groups[case, mode][rep] = {k: int(v) for k, v in row.items()}
    for (case, mode), group in sorted(groups.items()):
        assert set(range(22)) == group.keys()
        ref = groups[case, 0]
        samples = range(2, 22)
        base = median(ref[i]['fill'] for i in samples)
        fill = median(group[i]['fill'] for i in samples)
        recheck = median(group[i]['recheck'] for i in samples)
        profile = group[1]
        yield dict(case=case, mode=MODES[mode], fill_ms=round(fill / 1e6, 4),
                   recheck_ms=round(recheck / 1e6, 4), speedup=round(base / fill, 3),
                   wins=sum(group[i]['fill'] < ref[i]['fill'] for i in samples),
                   allocations=profile['allocs'], nodes=profile['nodes'],
                   **{k + '_ms': round(profile[k] / 1e6, 4)
                      for k in ('build', 'intern', 'lower', 'check')})


def write(rows):
    rows = list(rows)
    out = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), lineterminator='\n')
    out.writeheader()
    out.writerows(rows)


if __name__ == '__main__':
    folder = Path(sys.argv[1])
    table = sys.argv[2]
    if table == 'fresh':
        paths = [folder / (name + '.csv')
                 for name in ('path', 'cuts', 'mix', 'deferred', 'reject')]
        rows = list(summarize(paths))
        assert len(rows) == 129
        assert sum(1 for key in read(paths) if key[0].startswith('reject')) == 70
        for key in ('reuse', 'builder', 'lowered', 'path', 'cut', 'lazy'):
            assert any(row[key] for row in rows), key
        write(rows)
    elif table in ('fixed', 'repeat'):
        rows = list(fixed(folder / (table + '.csv')))
        assert len(rows) == (81 if table == 'fixed' else 54)
        write(rows)
    else:
        sys.exit('expected fresh, fixed or repeat')
