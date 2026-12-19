"""Materialize each case as one independent Proverb package."""
import json
from pathlib import Path
import sys


def generate(root, out):
    source = json.loads((root / 'perf/compact-certificates.json').read_text())['cases']
    cases = {name: entry['source'] for name, entry in source.items()}
    cases['package'] = ''.join(
        cases[name].split('fn main()')[0].replace('fn test(', f'fn test{i}(')
        for i, name in enumerate(['linear4', 'linear12', 'linear20', 'automatic',
                                  'wide12', 'equality', 'order', 'fact'] * 2)
    ) + 'fn main() {}\n'
    cases["reflect"] = "fn test(x: u32, y: u32) { if x < y { prove!(x < y); } }"
    cases['sum'] = ('fn test(x: u32, y: u32, a: u32, b: u32) '
                    'needs(@(x < a), @(y < b)) { prove!(x + y <= a + b) by linear; }')
    cases['rejectstrict'] = ('fn test(x: u32, y: u32) needs(@(x <= y)) '
                             '{ prove!(x < y) by linear; }')
    cases['rejectcut'] = cases['weighted'].replace('x <= 1', 'x < 1')
    cases['rejectcycle'] = ('fn test(a: u32, b: u32, c: u32) '
                            'needs(@(a <= b), @(b <= a)) { prove!(a < c) by linear; }')
    xs = [f'x{i}' for i in range(36)]
    args = ', '.join(f'{x}: u32' for x in xs)
    links = ', '.join(f'@({a} < {b})' for a, b in zip(xs, xs[1:]))
    cases['rejectcap'] = f'fn test({args}) needs({links}) {{ prove!(x0 < x35) by linear; }}'
    for n in [4, 10]:
        terms = xs[:n]
        args = ', '.join(f'{x}: Nat' for x in terms)
        bounds = ', '.join(f'h{i}: @(2 * {x} <= 5)' for i, x in enumerate(terms))
        total = ' + '.join(terms)
        cases[f'cuts{n}'] = f'logic fn test({args}, {bounds}) -> @({total} <= {2*n}) {{ _ }}'
        cases[f'rejectcuts{n}'] = cases[f'cuts{n}'].replace(f'<= {2*n})', f'<= {2*n-1})')
    args = ', '.join(f'b{i}: bool' for i in range(20))
    facts = ', '.join(f'@(a ==> b{i})' for i in range(20))
    # The final implication needs a premise that one forward step can derive.
    cases['forward'] = (f'fn test(a: bool, {args}, c: bool) '
                        f'needs(@(a), {facts}, @(b19 ==> c)) {{ prove!(c); }}')
    cases['rejectforward'] = cases['forward'].replace('@(a), ', '')
    cases["lazy"] = (cases["forward"].replace("c: bool", "x: u32, y: u32, z: u32")
                     .replace("@(b19 ==> c)", "@(a ==> x < y), @(y < z)")
                     .replace("prove!(c)", "prove!(x < z)"))
    for name, body in cases.items():
        path = out / name
        path.mkdir(exist_ok=True, parents=True)
        if 'fn main(' not in body:
            body += '\nfn main() {}\n'
        (path / 'main.prvb').write_text(body)


if __name__ == '__main__':
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
