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


def number(term):
    return term['nat'].get('n', term['nat'].get('value'))


def applications(tree, names):
    """Visit each maximal application of a requested constant once."""
    if isinstance(tree, list):
        for child in tree:
            yield from applications(child, names)
    elif isinstance(tree, dict):
        head, args = spine(tree)
        if head in names:
            yield head, args
            return
        for child in tree.values():
            yield from applications(child, names)


def array_projection(args):
    # PSigma.snd (List E) (fun xs => Eq Nat (List.length E xs) N) b
    ty, family, array = args
    if spine(ty)[0] != 'List' or 'lam' not in family:
        return None
    eq, sides = spine(family['lam']['body'])
    if eq != 'Eq' or len(sides) != 3 or spine(sides[0]) != ('Nat', []):
        return None
    head, length = spine(sides[1])
    if head != 'List.length' or len(length) != 2 or binding(length[1]) != '#0':
        return None
    return binding(array), int(number(sides[2]))


def lengths(tree):
    # The same projection can occur in several transports.
    return sorted({p for _, args in applications(tree, {'PSigma.snd'})
                   if (p := array_projection(args)) is not None})


def binding(term, scope=()):
    if 'bound' in term:
        index = term['bound']['index']
        return scope[index] if index < len(scope) else '#' + str(index - len(scope))
    if 'var' in term:
        return term['var']['x']
    head, args = spine(term)
    if head in ('PSigma.fst', 'PSigma.snd') and len(args) == 3:
        ty, params = spine(args[1])
        if params or ty not in ('u8.fits', 'u32.fits'):
            raise ValueError('unknown snapshot projection')
        ty = ty.removesuffix('.fits')
        return (ty + ':' if head == 'PSigma.snd' else '') + binding(args[2], scope)
    if head in ("Nat.le_of_eq'", "Nat.ge_of_eq'") and len(args) == 3:
        return head[4:6] + ':' + binding(args[-1], scope)
    if head in ('std::logical::len', 'List.length') and len(args) == 2:
        projections = [p for _, xs in applications(args[1], {'PSigma.fst'})
                       if (p := array_projection(xs)) is not None]
        if len(projections) == 1:
            return 'len:' + projections[0][0]
    raise ValueError(('unknown linear binding', head))


def evidence(head, args, scope=(), depth=0):
    if head == 'Nat.le_of_not_lt':
        if scope or len(args) != 3:
            raise ValueError('unexpected denied goal')
        return evidence(*spine(args[-1]['lam']['body']), scope=('deny',))
    if head == 'Lin.split_ne':
        _, _, proof, left, right = args
        inside = (f'case:{depth}', *scope)
        def branch(lam):
            return evidence(*spine(lam['lam']['body']), scope=inside, depth=depth+1)
        return dict(split=binding(proof, scope), left=branch(left), right=branch(right))
    if head != 'Lin.holds':
        raise ValueError(('unexpected linear step', head))
    s, c, proof, *rest = args
    refl, values = spine(proof)
    if refl != "Eq.refl" or [spine(v) for v in values] != [("Bool", []), ("Bool.true", [])]:
        raise ValueError("expected Eq.refl Bool true")
    return dict(statement=number(s), steps=number(c), args=[binding(t, scope) for t in rest])


def certificates(tree):
    for head, args in applications(tree, {'Nat.le_of_not_lt', 'Lin.split_ne', 'Lin.holds'}):
        yield evidence(head, args)


HERE = Path(__file__).resolve().parent
ACCEPT = {'add', 'call', 'length', 'length_fallback', 'parity', 'ret', 'split', 'trans', 'u8ok', 'weighted'}
REJECT = {'bound', 'disconnected', 'disjunction', 'length_past', 'length_premise',
          'overflow', 'product', 'ret_local', 'ret_shadow', 'stale', 'u8bad'}
GAPS = {'shadow': 'reject', 'minus': 'accept', 'negative_zero': 'reject'}


def mutations(cases):
    def change(source, label, **patch):
        entry = deepcopy(cases[source])
        entry['name'] = label
        entry['certificate'] = {**(entry['certificate'] or {}), **patch}
        return entry

    proof = cases['split']['certificate']
    yield change('split', 'swapped-branches', left=proof['right'], right=proof['left'])
    yield change('split', 'repeated-branch', right=proof['left'])
    yield change('split', 'wrong-disequality', split='#1')
    for label, sizes in [('wrong-size', [('b', 5)]), ('wrong-array', [('c', 4)]),
                         ('no-transport', []), ('duplicate-length', [('b', 4)] * 2)]:
        yield dict(deepcopy(cases['length']), name=label, lengths=sizes)
    yield dict(deepcopy(cases['length_fallback']), name='rewritten-fact', lengths=[('b', 4)])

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
    # x <= k, x != 1, ..., x != k forces zero. Relax the upper
    # bound by one and k+1 witnesses the failed goal.
    for k in (1, 2, 3):
        excluded = ', '.join(f'a{i}: @(!(x === {i}))' for i in range(1, k+1))
        for maximum, verdict in [(k, 'accept'), (k+1, 'reject')]:
            yield (f'split_{k}_{verdict}', verdict,
                   f'logic fn f(x: Nat, h: @(x <= {maximum}), {excluded}) '
                   '-> @(x <= 0) { prove!(x <= 0) by linear }\n')
    yield ('disconnected_split', 'reject',
           'logic fn f(x: Nat, y: Nat, h: @(x <= 3), k: @(y !== y)) '
           '-> @(x <= 2) { prove!(x <= 2) by linear }\n')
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
        case['lengths'] = []
        if rust == 'accept' and name not in GAPS:
            tree = json.loads(proc.stdout)['program']
            case['lengths'] = lengths(tree)
            proofs = list(certificates(tree))
            if len(proofs) != 1:
                raise ValueError((name, 'expected one Lin.holds application'))
        case['certificate'] = proofs[0] if proofs else None
        expected[case['name']] = 'gap' if name in GAPS else rust
    for case in mutations(cases):
        doc['cases'].append(case)
        expected[case['name']] = 'invalid-certificate'
    for side in ('left', 'right'):
        missing = deepcopy(cases['split'])
        missing['certificate'][side] = None
        missing['name'] = 'missing-' + side
        doc['cases'].append(missing)
        expected[missing['name']] = 'gap'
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
    if cases['length']['lengths'] != [('b', 4)] or cases['length_fallback']['lengths']:
        raise ValueError('expected a rewrite and a fallback respectively')
    if rows['length_past.prvb']['atSize'] != [4] or rows['length_past.prvb']['witness'] is None:
        raise ValueError('both length attempts need a counterexample')
    if rows['disconnected_split.prvb']['facts'] != ['#1']:
        raise ValueError('unreachable disequality')
    for k in (1, 2, 3):
        if rows[f'split_{k}_reject.prvb']['witness'] != [k+1]:
            raise ValueError('wrong witness for exclusions')
    for name in ['transplant', 'after-write', 'unreachable', 'denied-goal', 'swapped-branches',
                 'repeated-branch', 'wrong-disequality', 'wrong-size', 'rewritten-fact']:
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
    subprocess.run(['lake', 'build', 'Reference.LinearEvidenceTests'], cwd=HERE, check=True)
    with TemporaryDirectory() as tmp:
        run(args.xtask.resolve(), args.proverb.resolve(), Path(tmp))
