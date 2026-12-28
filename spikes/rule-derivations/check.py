"""Reproduce from this checkout with Python 3.10+ and the Lean toolchain in lean/."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LEAN = ROOT / 'lean'
FILES = ['Selection', 'Resolution', 'Numbers', 'Ownership', 'Contract', 'Existing', 'Interfaces', 'Widths', 'Tests',
         'Branch', 'BranchSemantics', 'Conservation', 'Correspondence', 'BranchTests', 'Scale']
# Helpers used in composition, in addition to every rule's entry point.
BRIDGES = ['crosses', 'Local.correct', 'Local.complete', 'Local.sound', 'Local.reject_sound',
           'Local.reject_complete', 'Local.disjoint', 'Local.preserves', 'Local.pipeline',
           'Local.classes', 'Local.checkedThroughErasure', 'Stage.total', 'Stage.exclusive',
           'Stage.ofDecision', 'orphanStage',
           'Branch.advance_iff', 'Branch.conflict_iff', 'Branch.correct', 'Branch.complete',
           'Branch.reject_complete', 'Branch.stage', 'Branch.close', 'Branch.verified',
           'Branch.action_sim', 'Branch.seal_events', 'Branch.simulation', 'Branch.throughErasure',
           'Branch.balance', 'Branch.lowerable', 'Branch.acceptance', 'Branch.rejection']


def require(cond, message):
    if not cond:
        raise SystemExit(message)


def definitions():
    rules = {}
    for path in sorted((ROOT / 'spec').glob('*.md')):
        lines = path.read_text().splitlines()
        fence = False
        start = None
        for i, line in enumerate(lines + ['# EOF']):
            if line.startswith('```'):
                fence = not fence
            if fence:
                continue
            rule = re.fullmatch(r'r\[([^\]]+)\]', line)
            if start is not None and (rule or line.startswith('#')):
                text = '\n'.join(lines[start:i]).rstrip()
                digest = hashlib.sha256(text.encode()).hexdigest()[:16]
                require(key not in rules, f'duplicate rule {key}')
                rules[key] = (path.name, start + 1, digest)
                start = None
            if rule:
                start, key = i, rule[1]
    return rules


def inventory():
    rules = definitions()
    rows = []
    for file in FILES:
        lines = (HERE / f'{file}.lean').read_text().splitlines()
        for i, line in enumerate(lines):
            if not line.startswith('-- spec: '):
                continue
            key = line[9:]
            require(key in rules, f'unknown rule {key}')
            match = re.match(r'theorem (\w+) ', lines[i+1])
            require(match and lines[i-1].startswith('-- '), f'{key}: missing theorem or scope')
            scope = []
            for prior in reversed(lines[:i]):
                if not prior.startswith('-- '):
                    break
                scope.insert(0, prior[3:])
            prefix = {'Ownership': 'Local.', 'Branch': 'Branch.', 'BranchSemantics': 'Branch.',
                      'Conservation': 'Branch.'}
            name = prefix.get(file, '') + match[1]
            # Include the theorem statement, so weakening its hypotheses or
            # conclusion also requests review. Bodies are checked by Lean.
            signature = '\n'.join(lines[i+1:]).split(':=', 1)[0].strip()
            digest = hashlib.sha256(signature.encode()).hexdigest()[:16]
            rows.append((key, file, i + 2, name, ' '.join(scope), *rules[key], digest))
    require(len(rows) == 55 and len({r[0] for r in rows}) == 54, 'expected 55 claims for 54 rules')
    require(len({row[3] for row in rows}) == len(rows), 'theorem counted twice')
    return rows


def index(rows):
    out = ['# Rule review index', '',
           'Each row names the precise claim to review. Fingerprints cover the English block and Lean statement separately.',
           'The links and fingerprints are generated with `python3 check.py --write-index`.', '',
           'English rule | Lean theorem | Scope | English | Statement', '--- | --- | --- | --- | ---']
    for key, file, line, name, claim, spec, start, digest, signature in rows:
        out.append(f'[`{key}`](../../spec/{spec}?plain=1#L{start}) | [`{name}`]({file}.lean#L{line}) '
                   f'| {claim} | `{digest}` | `{signature}`')
    return '\n'.join(out) + '\n'


def run(args, cwd, env=None, fail=False):
    res = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    require((res.returncode > 0 if fail else res.returncode == 0),
            f'unexpected exit {res.returncode} from {args}\n{res.stdout[-4000:]}')
    return res.stdout


def audit(tmp, env, rows):
    names = {'Ground.' + n for n in [r[3] for r in rows] + BRIDGES}
    (tmp / 'Audit.lean').write_text('import Tests\nimport BranchTests\nimport Conservation\nimport Correspondence\n' +
        ''.join(f'#print axioms {n}\n' for n in sorted(names)))
    output = run(['lean', 'Audit.lean'], tmp, env)
    seen = set()
    for name, deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output):
        extra = set(deps.split(', ')) - {'', 'propext', 'Classical.choice', 'Quot.sound'}
        require(not extra, f'{name} uses {extra}')
        seen.add(name)
    require(seen == names, f'missing or unexpected proofs {seen ^ names}')
    print(f'{len({r[0] for r in rows})} rules, {len(rows)} claims, {len(names)} audited declarations')


# Each substitution must compile as an implementation change and then actually
# fail inside the specified proof. Keep the checkout and its .oleans untouched.
MUTANTS = [
    ('Reference/Organization/Modules', 'Resolution', 'orphan',
     'if implCrate == traitCrate then', 'if true then'),
    ('Reference/Types', 'Numbers', 'literal',
     'if negative then magnitude ≤ limit', 'if negative then magnitude < limit'),
    (None, 'Ownership', 'passing',
     'then .ok (.copy, s)', 'then .ok (.copy, .spent)'),
    (None, 'Ownership', 'correct',
     '| .full _, .linear => .error .unconsumed', '| .full _, .linear => .ok [.endLocal]'),
    (None, 'Ownership', 'erasure',
     '| .drop :: xs => .cleanup :: erase xs', '| .drop :: xs => erase xs'),
    (None, 'Branch', 'phase',
     '| .fresh, .fresh => .fresh', '| .fresh, _ => .fresh'),
    (None, 'Branch', 'conflict_iff',
     'decide (k i = .linear) &&', 'decide (k i = .managed) &&'),
    (None, 'BranchSemantics', 'action_sim',
     'put b j (b i)', 'put b j (b j)'),
    (None, 'BranchSemantics', 'seal_events',
     '.reverse.filter fun i => r i', '.filter fun i => r i'),
    (None, 'Widths', 'targetWidth',
     '(!size || width == target)', '(size || width == target)'),
]


def mutate(tmp, env):
    for i, (module, file, label, old, new) in enumerate(MUTANTS):
        proof = (HERE / f'{file}.lean').read_text()
        path = LEAN / f'{module}.lean' if module else HERE / f'{file}.lean'
        src = path.read_text()
        require(src.count(old) == 1, f'mutant stale in {file}: {old}')
        changed = src.replace(old, new)
        if module:
            # Load an edited copy of the actual implementation in place of the original.
            name = f'Changed{i}'
            (tmp / f'{name}.lean').write_text(changed)
            run(['lean', '-o', f'{name}.olean', f'{name}.lean'], tmp, env)
            proof = proof.replace('import ' + module.replace('/', '.'), 'import ' + name)
        else:
            proof = changed
        name = f'Probe{i}.lean'
        (tmp / name).write_text(proof)
        output = run(['lean', name], tmp, env, fail=True)
        lines = proof.splitlines()
        start = next(j for j, l in enumerate(lines, 1) if l.startswith(f'theorem {label} '))
        end = next((j for j, l in enumerate(lines, 1)
                    if j > start and re.match(r'(theorem|def|inductive|end) ', l)), len(lines)+1)
        errors = [int(n) for n in re.findall(rf'{name}:(\d+):\d+: error', output)]
        require(errors and min(errors) >= start and min(errors) < end, output[:1300])
        print(f'caught in {file}.{label}: {old} -> {new}')


def rust_probes(tmp, binary):
    baseline = json.loads((HERE / 'program.json').read_text())
    for width, size, value in [(8,False,0), (8,False,256), (7,False,0), (32,True,0), (64,True,0)]:
        ty = dict(width=width, signed=False, size=size)
        baseline['fns'][0][1]['ret']['owned']['ty']['int'] = ty
        baseline['bodies'][0][1]['ret']['o']['const']['c']['int'] = dict(ty, value=str(value))
        path = tmp / 'program.json'
        path.write_text(json.dumps(baseline))
        res = subprocess.run([binary, 'check', '--core', str(path)], cwd=ROOT,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        verdict = 'accepted' if res.returncode == 0 else res.stdout.splitlines()[0]
        require(res.returncode == 0 or 'P0900' in verdict, res.stdout)
        print(f'width={width} size={size} value={value} Rust={verdict}')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-index', action='store_true')
    parser.add_argument('--mutations', action='store_true')
    parser.add_argument('--scale', action='store_true')
    parser.add_argument('--rust', type=Path, help='path to the proverb binary for direct Core probes')
    args = parser.parse_args()
    rows = inventory()
    table = index(rows)
    path = HERE / 'Rules.md'
    require(args.write_index or path.read_text() == table,
            'rule, scope or location changed. Review Rules.md before regenerating.')
    run(['lake', 'build', 'Reference.Organization.Packages', 'Reference.Organization.Builtins',
         'Reference.TransformRegistry', 'Reference.Check', 'Reference.Parse.Grammar', 'Reference.Resolve', 'Proverb.CoreSpec.IRRun'], LEAN)
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        tmp = Path(folder)
        paths = run(['lake', 'env', 'printenv', 'LEAN_PATH'], LEAN).strip()
        paths = os.pathsep.join(str((LEAN / p).resolve()) for p in paths.split(os.pathsep))
        toolchain = Path(run(['lean', '--print-prefix'], LEAN).strip())
        env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + paths,
                   PATH=str(toolchain / 'bin') + os.pathsep + os.environ['PATH'])
        for file in FILES:
            start = time.monotonic()
            output = run(['lean', '-DwarningAsError=true', '-o', tmp / f'{file}.olean',
                          f'{file}.lean'], HERE, env)
            if output.strip():
                print(output)
            print(f'{file}: {time.monotonic() - start:.2f}s', flush=True)
        run(['lean', '-DwarningAsError=true', 'Transformations.lean'], HERE, env)
        audit(tmp, env, rows)
        print(run(['lean', '--run', 'Widths.lean'], HERE, env), end='')
        if args.scale:
            print(run(['lean', '--run', 'Scale.lean'], HERE, env), end='')
        if args.rust:
            rust_probes(tmp, args.rust.resolve())
        if args.mutations:
            mutate(tmp, env)
    if args.write_index:
        path.write_text(table)


if __name__ == '__main__':
    main()
