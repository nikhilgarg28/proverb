"""Select one file per distinct audited Core program for the Lean reference."""
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])
seen = set()
for name in ('path', 'cuts', 'mix', 'deferred'):
    with (root / (name + '.csv')).open() as f:
        for row in csv.DictReader(f):
            if row['pass'] == '0' and row['hash'] not in seen:
                seen.add(row['hash'])
                print(root / 'export' / (row['case'] + '-' + row['mode'] + '.json'))
