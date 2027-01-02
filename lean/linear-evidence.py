"""Read proposed Lin.holds applications from the existing elab --core JSON."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def spine(term):
    args = []
    while isinstance(term, dict) and 'app' in term:
        app = term['app']
        if 'f' not in app and 'fn' not in app:
            break
        args.append(app.get('a', app.get('arg')))
        term = app.get('f', app.get('fn'))
    if not isinstance(term, dict):
        return None, []
    return term.get('const', term.get('constant', {})).get('name'), args[::-1]


def binding(term):
    if 'bound' in term:
        return '#' + str(term['bound']['index'])
    if 'var' in term:
        return term['var']['x']
    head, args = spine(term)
    if head in ('PSigma.fst', 'PSigma.snd') and len(args) == 3:
        ty, params = spine(args[1])
        if params or ty not in ('u8.fits', 'u32.fits'):
            raise ValueError('unknown snapshot projection')
        ty = ty.removesuffix('.fits')
        return (ty + ':' if head == 'PSigma.snd' else '') + binding(args[2])
    if head in ("Nat.le_of_eq'", "Nat.ge_of_eq'") and len(args) == 3:
        return head[4:6] + ':' + binding(args[-1])
    raise ValueError(term)


def certificates(tree):
    if isinstance(tree, list):
        for child in tree:
            yield from certificates(child)
    elif isinstance(tree, dict):
        head, args = spine(tree)
        if head == 'Lin.holds':
            s, c, proof, *rest = args
            refl, values = spine(proof)
            if refl != "Eq.refl" or [spine(v) for v in values] != [("Bool", []), ("Bool.true", [])]:
                raise ValueError("expected Eq.refl Bool true")
            def number(term):
                return term['nat'].get('n', term['nat'].get('value'))
            yield dict(statement=number(s), steps=number(c), args=list(map(binding, rest)))
            return
        for child in tree.values():
            yield from certificates(child)


HERE = Path(__file__).resolve().parent
ACCEPT = {'add', 'call', 'parity', 'ret', 'trans', 'u8ok', 'weighted'}
REJECT = {'bound', 'disconnected', 'disjunction', 'overflow', 'product', 'ret_local',
          'ret_shadow', 'stale', 'u8bad'}
GAPS = {'shadow': 'reject', 'minus': 'accept', 'negative_zero': 'reject'}


def mutations(cases):
    def change(source, label, **patch):
        entry = deepcopy(cases[source])
        entry['name'] = label
        entry['certificate'] = {**(entry['certificate'] or {}), **patch}
        return entry

    weighted = cases['weighted']['certificate']
    yield change('weighted', 'coefficient', statement=weighted['statement'].replace('9482', '9483', 1))
    yield change('trans', 'atoms', args=['a', 'c', 'b', "_'1", '_'])
    yield change('add', 'premise', args=['b', 'a', '_', "_'1"])
    yield change('call', 'denied-goal', statement='91908491809690829180')
    yield change('call', 'stored-proof', steps='0')
    yield change('bound', 'transplant', **cases['call']['certificate'])
    # 4 <= n proves 3 <= n before x is overwritten with 1.
    yield change('stale', 'after-write', statement='91908491809690839180',
                 steps='908181908081', args=['n', '_'])
    # The two facts about y prove anything, but neither shares an atom
    # with 8 <= x. The two steps add 4 <= y and y + 1 <= 2.
    yield change('disconnected', 'unreachable', statement='929084918196918192908296908109180',
                 steps='908181908281', args=['#3', '#2', '#1', '#0'])


def generated():
    # With y >= 1 the maximum x is two. A fact about z is disconnected.
    for k in (2, 5):
        for reverse in (False, True):
            facts = [f'h: @({k} * x + y <= {2 * k + 1})', 'j: @(y >= 1)', 'u: @(z <= 3)']
            if reverse:
                facts.reverse()
            for op, verdict in [('<', 'reject'), ('<=', 'accept')]:
                name = f'bound_{k}_{int(reverse)}_{verdict}'
                yield name, verdict, (f"logic fn f(x: Nat, y: Nat, z: Nat, {', '.join(facts)}) "
                                      f"-> @(x {op} 2) {{ _ }}\n")


def run(xtask, proverb, work):
    fixtures = work / 'cases'
    shutil.copytree(HERE / 'Reference/finish/linear', fixtures)
    verdicts = {**dict.fromkeys(ACCEPT, 'accept'), **dict.fromkeys(REJECT, 'reject'), **GAPS}
    for name, verdict, program in generated():
        (fixtures / (name + '.prvb')).write_text(program)
        verdicts[name] = verdict
    source = work / 'input.json'
    subprocess.run([xtask, 'shared-input', source, '--directory', fixtures], check=True)
    doc = json.loads(source.read_text())
    cases = {Path(c['name']).stem: c for c in doc['cases']}
    if set(cases) != verdicts.keys():
        raise ValueError('unexpected linear fixture set')
    expected = {}
    for name, case in cases.items():
        path = fixtures / (name + '.prvb')
        proc = subprocess.run([proverb, 'elab', '--core', path], capture_output=True)
        rust = verdicts[name]
        if rust == 'reject':
            if proc.returncode != 1 or b'error[P0312]' not in proc.stderr:
                raise RuntimeError((name, proc.returncode, proc.stderr.decode()))
        else:
            proc.check_returncode()
        proofs = []
        if rust == 'accept' and name not in GAPS:
            proofs = list(certificates(json.loads(proc.stdout)['program']))
            if len(proofs) != 1:
                raise ValueError((name, 'expected one Lin.holds application'))
        case['certificate'] = proofs[0] if proofs else None
        expected[case['name']] = 'gap' if name in GAPS else rust
    for case in mutations(cases):
        doc['cases'].append(case)
        expected[case['name']] = 'invalid-certificate'
    missing = deepcopy(cases['call'])
    missing.update(name='missing-proof', certificate=None)
    doc['cases'].append(missing)
    expected['missing-proof'] = 'gap'
    source.write_text(json.dumps(doc))
    output = work / 'verdicts.json'
    subprocess.run(['lake', 'env', 'lean', '--run', 'LinearEvidenceMain.lean', source, output],
                   cwd=HERE, check=True)
    rows = json.loads(output.read_text())
    for name, verdict in expected.items():
        row = rows[name]
        print(name, row['verdict'], row.get('witness') or row.get('reason', ''))
        if row['verdict'] != verdict:
            raise ValueError((name, verdict, row))
    for name in ['transplant', 'after-write', 'unreachable', 'denied-goal']:
        if not rows[name]['validNumerals']:
            raise ValueError((name, 'mutation must have a valid arithmetic proof'))
    if rows['shadow.prvb'].get('reason') or rows['missing-proof'].get('reason'):
        raise ValueError('expected a checked obligation without either kind of evidence')
    if rows['disconnected.prvb']['facts'] or rows['bound.prvb']['witness'] != [4]:
        raise ValueError('unexpected reachable facts or counterexample')
    for name in ('ret_local.prvb', 'ret_shadow.prvb'):
        if rows[name]['atoms'] != ['n'] or rows[name]['witness'] != [0]:
            raise ValueError((name, 'returning 5 must violate the postcondition at n = 0'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--xtask', type=Path, required=True)
    parser.add_argument('--proverb', type=Path, required=True)
    args = parser.parse_args()
    subprocess.run(['lake', 'build', 'Reference.LinearEvidence'], cwd=HERE, check=True)
    with TemporaryDirectory() as tmp:
        run(args.xtask.resolve(), args.proverb.resolve(), Path(tmp))
