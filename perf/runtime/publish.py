#!/usr/bin/env python3
"""Append one verified record to the dedicated runtime-results branch (never main)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import history
import report


def publish(repository, remote, record_path, raw_path):
    record = json.loads(record_path.read_text())
    raw = json.loads(raw_path.read_text())
    if raw.get('run_id') != record.get('run_id') or hashlib.sha256(raw_path.read_bytes()).hexdigest() != record['artifact']['sha256']:
        raise ValueError('record and raw artifact do not match')
    run_id = record['run_id']
    if not run_id or any(c not in 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-' for c in run_id):
        raise ValueError('unsafe run_id')
    env = {**os.environ, 'GIT_AUTHOR_NAME': 'Proverb benchmarks', 'GIT_COMMITTER_NAME': 'Proverb benchmarks',
           'GIT_AUTHOR_EMAIL': 'benchmarks@users.noreply.github.com', 'GIT_COMMITTER_EMAIL': 'benchmarks@users.noreply.github.com'}
    def git(*args, cwd=repository, input=None):
        return subprocess.run(['git', *args], cwd=cwd, input=input, capture_output=True, text=True, check=True, env=env).stdout.strip()
    existing = subprocess.run(['git', 'ls-remote', '--exit-code', remote, 'refs/heads/runtime-results'],
                              cwd=repository, capture_output=True, text=True)
    if existing.returncode == 0:
        git('fetch', remote, 'refs/heads/runtime-results')
        base = git('rev-parse', 'FETCH_HEAD')
    elif existing.returncode == 2:
        tree = git('mktree', input='')
        base = git('commit-tree', tree, '-m', 'Initialize runtime benchmark history')
    else:
        raise RuntimeError(existing.stderr)
    with tempfile.TemporaryDirectory(prefix='proverb-runtime-results-') as directory:
        worktree = Path(directory)/'results'
        git('worktree', 'add', '--detach', str(worktree), base)
        try:
            artifact = Path('runs')/(run_id+'.json')
            (worktree/artifact).parent.mkdir(exist_ok=True)
            record['artifact']['path'] = str(artifact)
            history.append_record(worktree/'log.jsonl', record)
            shutil.copyfile(raw_path, worktree/artifact)
            records = [json.loads(line) for line in (worktree/'log.jsonl').read_text().splitlines()]
            for metric in ('time', 'ratio', 'compile'):
                (worktree/(metric+'.html')).write_text(report.render(records, metric))
            git('add', 'log.jsonl', str(artifact), 'time.html', 'ratio.html', 'compile.html', cwd=worktree)
            git('commit', '-m', 'Record runtime benchmark '+run_id, cwd=worktree)
            # No force: a concurrent writer causes failure rather than lost history.
            git('push', remote, 'HEAD:refs/heads/runtime-results', cwd=worktree)
        finally:
            git('worktree', 'remove', '--force', str(worktree))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument('--remote', default='origin')
    parser.add_argument('--record', type=Path, required=True, help='a JSONL file containing exactly one record')
    parser.add_argument('--raw', type=Path, required=True)
    args = parser.parse_args()
    publish(args.repository.resolve(), args.remote, args.record, args.raw)
