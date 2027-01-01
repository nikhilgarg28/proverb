"""Build and run the model's tests: the `ElabTests` library, whose checks
run as it is built, and every `test-*` executable in lakefile.toml.

One `lake build` builds them all, in parallel, reusing whatever is already
built. The executables then run side by side. A rule inventory failure
is reported after the tests and also makes the script exit with status 1.

    python3 run-tests.py              # all of them
    python3 run-tests.py enum loop    # executables whose name has a word
    python3 run-tests.py --skip NAME  # build all, run all but that one
"""
import concurrent.futures
import os
from pathlib import Path
import subprocess
import sys
import time
import tomllib

from rule_inventory import check as check_rule_inventory

HERE = Path(__file__).resolve().parent


def executables():
    with open(HERE / 'lakefile.toml', 'rb') as f:
        lake = tomllib.load(f)
    return [e['name'] for e in lake.get('lean_exe', []) if e['name'].startswith('test-')]


def run(name):
    start = time.monotonic()
    done = subprocess.run([str(HERE / '.lake' / 'build' / 'bin' / name)], cwd=HERE,
                          capture_output=True, text=True)
    return name, done, time.monotonic() - start


def main(words):
    skipped = None
    if words[:1] == ['--skip']:
        skipped, words = words[1], words[2:]
        if skipped not in executables():
            print(f'error: no test executable {skipped}', file=sys.stderr)
            return 2
    inventory_error = None
    if not words:
        try:
            print(f"checked {check_rule_inventory()} spec rule statuses")
        except ValueError as error:
            inventory_error = error
    names = [n for n in executables() if all(w in n for w in words)]
    targets = ([] if words else ['ElabTests']) + names
    start = time.monotonic()
    failed = []
    build_failed = subprocess.run(['lake', 'build', *targets], cwd=HERE).returncode != 0
    if build_failed:
        print('error: the tests do not build', file=sys.stderr)
    else:
        print(f'built {len(targets)} targets in {time.monotonic() - start:.1f} s')
        if skipped:
            names = [n for n in names if n != skipped]
            print(f'skipped {skipped}')
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 1) as pool:
            for name, done, took in pool.map(run, names):
                ok = done.returncode == 0
                print(f'{"ok  " if ok else "FAIL"} {name} ({took:.1f} s)')
                if not ok:
                    failed.append(name)
                    sys.stdout.write(done.stdout)
                    sys.stderr.write(done.stderr)
        print(f'{len(names) - len(failed)} of {len(names)} executables passed '
              f'in {time.monotonic() - start:.1f} s', flush=True)
    if inventory_error is not None:
        print(inventory_error, file=sys.stderr)
    return int(build_failed or bool(failed) or inventory_error is not None)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
