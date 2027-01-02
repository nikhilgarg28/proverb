"""Read proposed Lin.holds applications from the existing elab --core JSON."""
from pathlib import Path
import json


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
        ty = spine(args[1])[0].removesuffix('.fits')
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
            s, c, _, *rest = args
            def number(term):
                return term['nat'].get('n', term['nat'].get('value'))
            yield dict(statement=number(s), steps=number(c), args=list(map(binding, rest)))
            return
        for child in tree.values():
            yield from certificates(child)


def prepare(d):
    doc = json.loads((d/'input.json').read_text())
    for case in doc['cases']:
        path = d/Path(case['name']).with_suffix('.core')
        proofs = list(certificates(json.loads(path.read_text())['program'])) if path.stat().st_size and path.stem != 'minus' else []
        case['certificate'] = proofs[0] if len(proofs) == 1 else None
    (d/'evidence.json').write_text(json.dumps(doc))
