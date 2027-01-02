"""Cross-check the Lean graph model, its generated LLVM IR and GenMC on finite tests."""
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from collections import defaultdict
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent


def run(*args, stdin=None, allow_error=False, cwd=None):
    p = subprocess.run(args, input=stdin, capture_output=True, text=True, cwd=cwd,
                       timeout=180)
    if p.returncode and not allow_error:
        raise RuntimeError(f"{args}: {p.stdout}\n{p.stderr}")
    return p


class Op(NamedTuple):
    kind: str
    loc: int
    val: int
    acq: int
    rel: int
    ir: str


def parse(desc):
    data, ir = desc.split(':')
    kind, *fields = data.split()
    return Op(kind, *map(int, fields), ir)


def cases(data):
    for row in data.splitlines():
        name, desc, *models = row.split('\t')
        ts = [[parse(op) for op in t.split(';')] for t in desc.split('|')]
        base, strict = [set(map(tuple, json.loads(m))) for m in models]
        assert strict and strict <= base
        yield name, ts, base, strict


def domain(ts):
    # Exhaust all tuples, including impossible combinations. Initialized to 0.
    writes = defaultdict(lambda: {0})
    for o in itertools.chain(*ts):
        if o.kind != 'L':
            writes[o.loc].add(o.val)
    return itertools.product(*(sorted(writes[o.loc])
                               for o in itertools.chain(*ts) if o.kind != 'S'))


def module(ts, target):
    # GenMC's pthread adapter ABI. Each read has a private result slot,
    # inspected only after joining every worker. Only the query can fail.
    lines = ['target triple = "x86_64-pc-linux-gnu"',
             'declare i32 @__VERIFIER_thread_create(ptr,ptr,ptr)',
             'declare ptr @__VERIFIER_thread_join(i64)',
             'declare void @__VERIFIER_assert_fail(ptr,ptr,i32)',
             '@msg = private constant [6 x i8] c"query\\00"']
    for x in sorted({o.loc for o in itertools.chain(*ts)}):
        lines.append(f'@x{x} = global i32 0, align 4')
    for i in range(len(target)):
        lines.append(f'@slot{i} = global i32 0, align 4')
    k = 0
    for t, ops in enumerate(ts):
        lines.append(f'define ptr @worker{t}(ptr %unused) {{')
        lines.extend(o.ir for o in ops)
        for j,o in enumerate(ops):
            if o.kind != 'S':
                lines.append(f'store i32 %r{j}, ptr @slot{k}, align 4')
                k += 1
        lines.extend(['ret ptr null', '}'])
    assert k == len(target)
    lines.append('define i32 @main() {')
    for i in range(len(ts)):
        lines.append(f'%id{i} = call i32 @__VERIFIER_thread_create(ptr null, ptr @worker{i}, ptr null)')
    for i in range(len(ts)):
        lines.extend([f'%t{i} = sext i32 %id{i} to i64',
                      f'call ptr @__VERIFIER_thread_join(i64 %t{i})'])
    last = 'true'
    for i, v in enumerate(target):
        lines.extend([f'%v{i} = load i32, ptr @slot{i}, align 4',
                      f'%match{i} = icmp eq i32 %v{i}, {v}',
                      f'%q{i} = and i1 {last}, %match{i}'])
        last = f'%q{i}'
    lines.extend([f'br i1 {last}, label %found, label %done', 'found:',
                  'call void @__VERIFIER_assert_fail(ptr @msg, ptr @msg, i32 1)',
                  'unreachable', 'done:', 'ret i32 0', '}'])
    return '\n'.join(lines) + '\n'


def reachable(path, model):
    p = run('genmc', '-disable-estimation', '-disable-mm-detector', '-' + model,
            str(path), allow_error=True)
    report = p.stdout + p.stderr
    if p.returncode == 0 and 'No errors were detected' in report:
        return False
    if 'Assertion violation: query' in report and p.returncode != 0:
        return True
    raise RuntimeError(f'GenMC {p.returncode}\n{report}')


def query(args):
    work, ts, target = args
    with tempfile.TemporaryDirectory(dir=work) as d:
        raw, opt = Path(d)/'case.ll', Path(d)/'optimized.ll'
        raw.write_text(module(ts, target))
        run('opt', '-S', '-passes=default<O2>', '-verify-each', str(raw), '-o', str(opt))
        return target, [reachable(src,model) for model,src in
                        itertools.product(['rc11','imm'], [raw,opt])]


def compare(work, programs):
    totals = defaultdict(int)
    for name, ts, base, strict in programs:
        sets = [set(), set(), set(), set()]
        universe = set(domain(ts))
        assert base <= universe
        with ThreadPoolExecutor(max_workers=4) as pool:
            jobs = [(work,ts,values) for values in sorted(universe)]
            for target, answers in pool.map(query,jobs):
                for s, found in zip(sets, answers, strict=True):
                    if found:
                        s.add(target)
        rc, rc_opt, imm, imm_opt = sets
        if name[:4] != 'seed':
            print(f'{name:18} {len(universe):2} tuples | RC11 {len(rc):2} | IMM {len(imm):2}',
                  flush=True)
        for model, actual, expected in [('rc11', rc, strict), ('imm', imm, base),
                                        ('rc11-O2', rc_opt, strict), ('imm-O2', imm_opt, base)]:
            if actual != expected:
                print(f'DIFFERENCE {name} {model} extra={actual-expected}, missing={expected-actual}',
                      flush=True)
                totals['mismatches'] += 1
            totals[model] += len(actual)
        totals['tuples'] += len(universe)
        if strict != base:
            print(f'  Additional tuples without po + rf acyclicity: {base-strict}')
    print(dict(totals), flush=True)
    assert not totals['mismatches']


def backend(work, programs):
    # Compile C builtins independently, then compare atomic opcode and ordering
    # with the emitted Lean instruction. Exercise all eight variants.
    forms = {(op.kind,op.acq,op.rel):op for _,ts,_,_ in programs
             for op in itertools.chain(*ts)}
    assert len(forms) == 8
    for (kind,a,r), op in sorted(forms.items()):
        order = {(0,0):'RELAXED',(1,0):'ACQUIRE',(0,1):'RELEASE',(1,1):'ACQ_REL'}[a,r]
        call = {'L':'return __atomic_load_n(p, ',
                'S':f'__atomic_store_n(p, {op.val}, ',
                'X':f'return __atomic_exchange_n(p, {op.val}, '}[kind]
        src = ('void' if kind == 'S' else 'unsigned') + ' probe(unsigned *p){' + call
        src += '__ATOMIC_' + order + ');}'
        ir = run('clang','-O1','-S','-emit-llvm','-x','c','-','-o','-',stdin=src).stdout
        body = op.ir.split(' = ')[-1].replace(f'@x{op.loc}', '%0')
        assert body in ir, (body,ir)
    print('Clang builtins match all 8 emitted LLVM instruction forms.')

    # Check actual code generation for two CPU targets.
    triples = ['x86_64-linux-gnu', 'aarch64-linux-gnu']
    for name, ts, _, _ in programs:
        ll = module(ts, next(domain(ts)))
        for triple in triples:
            asm = run('llc','-O2','-mtriple='+triple,'-o','-','-',stdin=ll).stdout
            if name in ('mp_R_A','mp_rlx_rlx','both_xchg'):
                code = asm.split('.globl\tmain')[0]
                if triple.startswith('aarch64'):
                    ins = re.findall(r'^\s+(ldar|stlr|ldr|str|ldaxr|stlxr)\s+w',code,re.M)
                    if name == 'both_xchg':
                        assert 'ldaxr' in ins and 'stlxr' in ins
                    else:
                        assert ('stlr' in ins) == ('ldar' in ins) == (name == 'mp_R_A')
                        assert 'str' in ins and 'ldr' in ins
                else:
                    ins = re.findall(r'^\s+(movl|xchgl|mfence)\s+',code,re.M)
                    assert ('xchgl' in ins) == (name == 'both_xchg')
                    if name != 'both_xchg':
                        assert 'movl' in ins
                print(name, triple, ' '.join(ins))
    print(f'llc compiled {len(programs)} modules for each of {len(triples)} targets.')

    # These two invalid mutations are rejected at IR parsing/verification time.
    ll = module(programs[0][1], (1,0))
    for old,new in [(' acquire,',' release,'), (' release,',' acquire,')]:
        bad = ll.replace(old,new)
        p = run('opt','-passes=verify','-disable-output','-',stdin=bad,allow_error=True)
        assert p.returncode and 'atomic' in p.stderr.lower(), p.stderr
        print('Rejected:', p.stderr.splitlines()[0])

    # LLVM accepts these weaker instructions. Check that they really break MP.
    p = work/'weak.ll'
    for order in ['release','acquire']:
        mutant = ll.replace(' '+order+',',' monotonic,')
        assert ll != mutant
        p.write_text(mutant)
        run('opt','-passes=verify','-disable-output',str(p))
        for model in ['rc11','imm']:
            assert reachable(p,model)
        print(f'Downgrading {order} passed LLVM verification and exposed (1,0) in both models.')


def plain(work):
    for rel, acq in itertools.product([True,False], repeat=2):
        code = (ROOT/'Handoff.c').read_text()
        if not rel:
            code = code.replace('memory_order_release','memory_order_relaxed')
        if not acq:
            code = code.replace('memory_order_acquire','memory_order_relaxed')
        path = work/'Handoff.c'
        path.write_text(code)
        for model in ['rc11','imm']:
            p = run('genmc','-disable-mm-detector','-disable-estimation','-'+model,
                    str(path),allow_error=True)
            report = p.stdout + p.stderr
            if rel and acq:
                assert p.returncode == 0 and 'No errors were detected' in report, report
            else:
                assert p.returncode != 0 and 'Non-atomic race' in report, report
        print('Guarded plain payload', 'release' if rel else 'relaxed',
              'acquire' if acq else 'relaxed', 'safe' if rel and acq else 'race')


def lean(work):
    os.environ['LEAN_PATH'] = str(work)
    def check(*args):
        return run('lean','-DwarningAsError=true',*args,cwd=ROOT).stdout
    check('-o',str(work/'Model.olean'),'Model.lean')
    print(check('Proofs.lean'), end='')
    programs = list(cases(check('--run','Litmus.lean')))
    assert len(programs) == 52
    print('Lean kernel checked the proofs and 10 closed examples.')
    # Make synchronization ineffective and verify that a concrete MP test fails.
    s = (ROOT/'Model.lean').read_text()
    corrupted = s.replace('po a b || sync es a b', 'po a b')
    assert corrupted != s
    mutant = work/'NoSync.lean'
    mutant.write_text(corrupted + '\nopen Weak Op\n' +
        'example : [1,0] ∉ outcomes [[store 0 42 false, store 1 1 true], ' +
        '[load 1 true, load 0 false]] false := by decide\n')
    p = run('lean',mutant.name,cwd=work,allow_error=True)
    assert p.returncode and 'decide' in p.stdout and 'false' in p.stdout, p
    print('Removing synchronization failed the Lean message-passing check.')
    return programs


def main():
    if not __debug__:
        raise SystemExit('This runner uses Python assertions. Run without -O.')
    for tool in ['lean','opt','clang','llc','genmc']:
        p = run(tool,'--version')
        print((p.stdout+p.stderr).splitlines()[0 if tool != 'genmc' else 1])
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        programs = lean(work)
        backend(work, programs)
        plain(work)
        compare(work, programs)
        print('All checks passed.')


if __name__ == '__main__':
    main()
