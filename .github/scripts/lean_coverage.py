"""Audit the joins between rules, Lean declarations, witnesses and stage runs."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = 'lean/source.json'
MODEL = ('lean/Reference/', 'lean/Proverb/', 'lean/SourceRunMain.lean')
VALIDITY = 'lean/Reference/Validity/'
INFRASTRUCTURE = {VALIDITY + file for file in ('Stage.lean', 'Traversal.lean')}
DECL = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|public)\s+)*"
                  r"(def|inductive|theorem)\s+([^\s(\[{:=]+)")
FIELDS = {'def': 'definitions', 'inductive': 'judgments', 'theorem': 'theorems'}
NOTE = re.compile(r'^- Lean (pending|reviewed) `([^ `]+)` — (\S.*)$', re.M)


def require(test, why):
    if not test:
        raise ValueError(why)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), 'duplicate JSON key')
    return obj


def read(path):
    return json.loads((ROOT / path).read_text(), object_pairs_hook=unique)


def rules(text):
    """Cover all clauses up to the next heading or rule, including fenced examples."""
    result, fence, key = {}, None, None
    for line in text.splitlines():
        if not fence:
            match = re.fullmatch(r'r\[([^\]]+)\]', line)
            if match:
                key = match[1]
                require(key not in result, f'duplicate rule {key}')
                result[key] = []
                continue
            if re.match(r'^#{1,6}(?:\s|$)', line):
                key = None
        marker = re.match(r'^(?:```+|~~~+)', line)
        if marker and fence is None:
            fence = marker[0]
        elif fence and line.startswith(fence) and not line[len(fence):].strip():
            fence = None
        if key is not None:
            result[key].append(line.rstrip())
    return {key: '\n'.join(lines).strip() for key, lines in result.items()}


def declarations(text):
    """Lint ordinary declaration lines. This is deliberately not a Lean parser."""
    previous = ''
    for line_no, line in enumerate(text.splitlines(), 1):
        match = DECL.match(line)
        if match:
            yield line_no, match[1], match[2], previous
        previous = line.strip()


def link_file(path, text, before, index):
    # Retain existing untagged definitions outside the joined source path.
    # The checked validity modules also require links for judgments and proofs.
    semantic = path.startswith(VALIDITY) and path not in INFRASTRUCTURE
    exempt = Counter(name for _, kind, name, note in declarations(before)
                     if kind == 'def' and not note.startswith(('-- spec: ', '-- plumbing: ')))
    audit = []
    for line, kind, name, note in declarations(text):
        row = {'line': line, 'kind': kind, 'name': name}
        if note.startswith('-- spec: '):
            refs = note.removeprefix('-- spec: ').split()
            require(refs and set(refs) <= index.keys(), f'{path} {name}: unknown spec link {refs}')
            row['rules'] = refs
            for key in refs:
                index[key].setdefault(FIELDS[kind], []).append(f'{path}#{name}')
        elif re.fullmatch(r'-- plumbing: \S.*', note):
            row['plumbing'] = note.removeprefix('-- plumbing: ')
        elif kind == 'def':
            require(exempt[name], f'{path} {name}: add -- spec: <rule ids> or -- plumbing: <reason>')
            exempt[name] -= 1
        if semantic:
            require('rules' in row, f'{path} {name}: add a semantic rule link to this {kind}')
        audit.append(row)
    return audit


def git(*args):
    return subprocess.check_output(['git', '-C', ROOT, *args], text=True)


def changes(base):
    """The checkout can be a PR merge commit. Compare to the common ancestor."""
    if not base:
        return {}
    base = git('merge-base', base, 'HEAD').strip()
    paths = git('diff', '--no-renames', '--name-status', '-z', base, 'HEAD').split('\0')
    return {path: ('' if kind == 'A' else git('show', f'{base}:{path}'))
            for kind, path in zip(paths[::2], paths[1::2])
            if path.startswith((*MODEL, 'issues/', 'spec/', 'litmus/', MANIFEST))
            and path.endswith(('.lean', '.md', '.prvb', '.json'))}


def notes(changed):
    result = {}
    for path, before in changed.items():
        if path.startswith('issues/') and (ROOT / path).exists():
            after = (ROOT / path).read_text()
            for status, key, _ in set(NOTE.findall(after)) - set(NOTE.findall(before)):
                result[key] = status
    return result


def automatic(text):
    errors = re.findall(r'//~\^* error(?:\[(\w+)\])?:', text)
    return (len(errors) == 1 and errors[0].startswith('P00')
            and not re.search(r'^// file: ', text, re.M))


def check_boundary(changed, evidence):
    """A design PR can record pending work without changing any Lean code."""
    reviewed = notes(changed)
    old, new = {}, {}
    for path, before in changed.items():
        after = (ROOT / path).read_text() if (ROOT / path).exists() else ''
        if path.startswith('spec/'):
            old.update(rules(before))
            new.update(rules(after))
        elif path == MANIFEST and before:
            previous = json.loads(before)
            for k in ('litmus', 'steps'):
                lost = set(previous[k]) - set(evidence[k])
                require(not lost, f'lost source {k}: {sorted(lost)}')
        elif path.startswith('litmus/') and path.endswith(('.accept.prvb', '.reject.prvb')):
            if path[7:] in evidence['litmus'] or reviewed.get(path) == 'pending':
                continue
            if path.endswith('.reject.prvb') and automatic(after):
                continue
            # An additional run is new evidence even in an old file.
            def runs(text):
                return Counter(re.findall(r'//~ run:.*', text))

            if runs(after) - runs(before) or (not before and path.endswith('.reject.prvb')):
                require(False, f'{path}: add a source witness or record a Lean pending note in issues/')
    for key, body in new.items():
        if key not in old:
            require(reviewed.get(key) == 'pending', f'{key}: record Lean pending in issues/')
        elif old[key] != body:
            require(key in reviewed, f'{key}: record Lean pending or reviewed in issues/')


def validity_roots(audit, changed):
    """A cited proof file must actually be built by the model tests."""
    previous = {rule for path, old in changed.items() if path.startswith(VALIDITY)
                for _, kind, _, note in declarations(old)
                if kind == 'theorem' and note.startswith('-- spec: ')
                for rule in note.removeprefix('-- spec: ').split()}
    cited = {rule for row in validity_proofs(audit) for rule in row['rules']}
    require(not previous - cited, f'lost validity theorem links: {sorted(previous - cited)}')
    expected = {p.removeprefix('lean/').removesuffix('.lean').replace('/', '.')
                for p in audit if p.startswith(VALIDITY)}
    if not expected:
        return
    imports = (ROOT / 'lean/Reference/Validity.lean').read_text().splitlines()
    missing = sorted(m for m in expected if f'import {m}' not in imports)
    require(not missing, f'validity modules missing from the proof audit: {missing}')
    lake = tomllib.loads((ROOT / 'lean/lakefile.toml').read_text())
    require(any(lib['name'] == 'ElabTests' and 'Reference.Validity' in lib.get('roots', [])
                for lib in lake.get('lean_lib', [])), 'ElabTests must build Reference.Validity')


def validity_proofs(audit):
    return [d for path, rows in audit.items() if path.startswith(VALIDITY)
            for d in rows if d['kind'] == 'theorem' and 'rules' in d]


def inventory(changed):
    index = {}
    for path in sorted((ROOT / 'spec').rglob('*.md')):
        for key in rules(path.read_text()):
            require(key not in index, f'duplicate rule {key}')
            index[key] = {'spec': str(path.relative_to(ROOT)), 'definitions': [], 'steps': [], 'litmus': []}
    ids = set(index)
    for line in (ROOT / 'lean/RULES.tsv').read_text().splitlines():
        if line and not line.startswith('#'):
            key, status, where = line.split('\t')
            require(key in ids and 'index' not in index[key], f'unknown or repeated RULES.tsv entry {key}')
            index[key]['index'] = [status, where]
    paths = [ROOT / MODEL[-1]]
    for directory in MODEL[:-1]:
        paths.extend((ROOT / directory).rglob('*.lean'))
    audit = {}
    for path in sorted(paths):
        rel = str(path.relative_to(ROOT))
        text = path.read_text()
        before = changed.get(rel, text)
        if rel in ('lean/Reference/Source.lean', 'lean/SourceRunMain.lean'):
            before = ''
        audit[rel] = link_file(rel, text, before, index)
    validity_roots(audit, changed)
    evidence = read(MANIFEST)
    check_boundary(changed, evidence)
    for step, refs in evidence['steps'].items():
        require(isinstance(refs, list) and refs and set(refs) <= ids, f'{step}: invalid rule links {refs}')
        for key in refs:
            require(index[key]['definitions'], f'{step}: no Lean declaration cites {key}')
            index[key]['steps'].append(step)
    selected = set(evidence['litmus'])
    selected.update(str(p.relative_to(ROOT / 'litmus')) for p in (ROOT / 'litmus').rglob('*.reject.prvb')
                    if automatic(p.read_text()))
    for case in sorted(selected):
        path = ROOT / 'litmus' / case
        require(path.resolve().is_relative_to(ROOT / 'litmus') and path.is_file(), f'missing {case}')
        refs = set(re.findall(r'//~ spec: (.*)', path.read_text()))
        refs = {ref.strip() for group in refs for ref in group.split(',')}
        require(refs and refs <= ids, f'{case}: invalid rule witness {refs}')
        for key in refs:
            index[key]['litmus'].append(case)
    return index, audit


def stage_check(stage, data, gaps):
    cases = data['cases']
    require(cases and data['uses'] and not data['disagreements'], f'{stage}: empty or failed comparison')
    require(len(cases) == len({row['case'] for row in cases}), f'{stage}: duplicate cases')
    extra = set(data['missing']) - set(gaps[stage])
    require(not extra, f'{stage}: uncovered diagnostics {sorted(extra)}')
    skipped = Counter()
    for row in cases:
        require(not row['unsupported'], f"{stage}: skipped program {row['case']}")
        for _, _, _, _, why in row['regions']:
            reason = re.sub(r'source implementation \d+:\d+', 'source implementation *', why)
            skipped[reason] += 1
    budget = Counter(gaps['regions']) if stage == 'types' else Counter()
    require(not skipped - budget, f'{stage}: additional skipped regions {dict(skipped - budget)}')
    return f"{len(cases)} programs, {data['uses']} facts, {data['errors']} diagnostic occurrences, " \
           f"{len(data['missing'])}/{data['codes']} codes outside the comparison, {sum(skipped.values())} regions skipped"


def dashboard(index):
    gaps = read('lean/reference-gaps.json')
    parse = read('compiler/target/reference/parse-coverage.json')
    lex, tree = parse['lex'], parse['parse']
    require(lex['agree'] and not lex['differ'] and lex['uncovered'] <= gaps['lex'], f'lexer drift {lex}')
    require(tree['trees'] and tree['rejections'] and not tree['differ'], f'parser drift {tree}')
    lines = [f"Lexer | {lex['agree']} agreements, {lex['uncovered']} unsupported",
             f"Parser | {tree['trees']} trees, {tree['rejections']} rejections, {tree['uncovered']} left to lexer"]
    reports = Path('compiler/target/lean-compare')
    for stage, width in [('resolve',64), ('types',32), ('types',64)]:
        data = read(reports / f'{stage}-{width}-coverage.json')
        lines.append(f'{stage} {width} | {stage_check(stage, data, gaps)}')
    src = read(reports / 'source-coverage.json')
    require(src['runs'] and src['rejects'], 'empty source comparison')
    selected = {case for rule in index.values() for case in rule['litmus']}
    actual = {name.removeprefix('litmus/').split(' run ')[0]
              for name in src['cases'] if name.startswith('litmus/')}
    require(actual == selected, f'source selection drift {sorted(actual ^ selected)}')
    for rule in index.values():
        rule['observations'] = sorted(name for name, case in src['cases'].items()
                                      if set(rule['steps']).intersection(case.get('steps', []))
                                      or name.removeprefix('litmus/').split(' run ')[0] in rule['litmus'])
    for ext in ['accept', 'reject']:
        files = [p for p in (ROOT / 'litmus').rglob(f'*.{ext}.prvb')
                 if ext == 'reject' or '//~ run:' in p.read_text()]
        covered = sum(str(p.relative_to(ROOT / 'litmus')) in selected for p in files)
        label = 'Accepted files with run lines' if ext == 'accept' else 'Rejected files'
        lines.append(f'{label} | {covered}/{len(files)} selected for independent comparison')
    lines.append(f"From source | {src['runs']} executions, {src['rejects']} rejections, "
                 f"{src['names']} names, {src['types']} type facts")
    return ['Stage | Compared', '--- | ---', *lines]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--base')
    parser.add_argument('--runs', action='store_true')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--declarations', type=Path)
    args = parser.parse_args()
    index, audit = inventory(changes(args.base))
    defs = [d for rows in audit.values() for d in rows if d['kind'] == 'def']
    cited = sum('rules' in d for d in defs)
    plumbing = sum('plumbing' in d for d in defs)
    counts = Counter(field for row in index.values() for field in row if row[field])
    unlinked = sum(not (row.get('index') or row['definitions'] or row['litmus']
                          or row.get('judgments') or row.get('theorems'))
                   for row in index.values())
    proofs = validity_proofs(audit)
    proved_parts = {rule for proof in proofs for rule in proof['rules']}
    lines = ['### Lean reference coverage', '',
             f'{len(proofs)} scoped theorem declarations in the validity modules cite '
             f'{len(proved_parts)} rule IDs. {len(index) - len(proved_parts)} IDs have no such citation.',
             f"{len(index)} rules including proposals. {counts['index']} in RULES.tsv, "
             f"{counts['definitions']} with explicitly linked definitions, "
             f"{counts['steps']} linked to translation steps, {counts['litmus']} cited by selected litmus files.",
             f'These sets overlap. {unlinked} lack an explicit link in this inventory.',
             f"Of {len(defs)} recognized Lean definitions, {cited} cite rules, "
             f"{plumbing} explain bookkeeping and {len(defs) - cited - plumbing} are untagged.",
             'Links record partial evidence, never proof of the entire rule.', '']
    if args.runs:
        lines += dashboard(index)
    if args.declarations:
        args.declarations.write_text(json.dumps(audit, indent=2) + '\n')
    if args.out:
        args.out.write_text(json.dumps(index, indent=2, sort_keys=True) + '\n')
    print('\n'.join(lines))
    if 'GITHUB_STEP_SUMMARY' in os.environ:
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as summary:
            print('\n'.join(lines), file=summary)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError) as e:
        sys.exit(f'Lean coverage: {e}')
