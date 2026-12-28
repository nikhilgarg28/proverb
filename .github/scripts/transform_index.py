"""Bidirectional lookup of rule transformations. Regenerate the Markdown with --write."""
import argparse
from collections import defaultdict
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
VALID = ROOT / 'lean/Reference/Validity'
SPIKE = ROOT / 'spikes/rule-derivations'
PAGE = VALID / 'TRANSFORMATIONS.md'
DECL = re.compile(r'^(?:(?:private|noncomputable) )?(?:def|theorem|inductive|abbrev) ([^\s({\[:]+)')


@dataclass
class Entry:
    name: str
    stage: str
    kind: str
    operation: str
    source: str
    owners: list[str]
    prior: list[str]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f'duplicate JSON key in {path}')
        return result
    return json.loads(path.read_text(), object_pairs_hook=unique)


def locations(path):
    lines = path.read_text().splitlines()
    result = {}
    for i, line in enumerate(lines):
        if match := DECL.match(line):
            tag = lines[i-1] if i else ''
            result[match[1]] = (f'{path.relative_to(ROOT)}#L{i+1}',
                                tag[9:].split() if tag.startswith('-- spec: ') else [])
    return result


def inventory():
    rules = {}
    for path in sorted((ROOT / 'spec').glob('*.md')):
        for i, line in enumerate(path.read_text().splitlines(), 1):
            if m := re.fullmatch(r'r\[([^\]]+)\]', line):
                rules[m[1]] = f'{path.relative_to(ROOT)}#L{i}'
    records = []
    ledger = read(VALID / 'clauses.json')
    links = defaultdict(dict)
    for owner, rule in ledger.items():
        for part in rule['parts']:
            for key in part['proofs']:
                links[key][owner] = links[key].get(owner, False) or 'revisedBy' not in part
    bound = set()
    for phase, modules in read(VALID / 'transforms.json').items():
        for module, focuses in modules.items():
            decls = locations(VALID / f'{module}.lean')
            for focus, names in focuses.items():
                for item in names:
                    site, _, name = item.rpartition('=')
                    site = site or name
                    key = f'{module}.{name}'
                    source, tags = decls[name]
                    if focus == 'stage':
                        owners = tags
                        prior = []
                        kind = 'stage decision'
                    else:
                        require(key in links, f'unowned transformation {key}')
                        bound.add(key)
                        owners = sorted(links[key])
                        prior = sorted(o for o in owners if not links[key][o])
                        kind = ('proof' if focus == 'evidence' else
                                'exact decision' if focus.startswith('decide ') else
                                'verdict decision' if focus.startswith('verdict ') else 'observation')
                    records.append(Entry(f'{module}.{site}', phase, kind, focus.removeprefix('decide ').removeprefix('verdict '), source, owners, prior))
    require(bound == links.keys(), f'missing claim sites: {links.keys() - bound}')

    for path in sorted([*(ROOT / 'lean/Reference').rglob('*.lean'), *(ROOT / 'lean').glob('*Tests.lean')]):
        source_text = path.read_text()
        if '-- schedule: ' not in source_text and not path.stem.endswith('Sites'):
            continue
        decls = locations(path)
        found = False
        for match in re.finditer(r'^-- schedule: (.+) \| (.+)\n-- spec: [^\n]+\ndef (\w+)', source_text, re.M):
            phase, label, name = match.groups()
            source, owners = decls[name]
            records.append(Entry(f'{path.stem}.{name}', phase, 'scheduled', label, source, owners, []))
            body = source_text[match.end():].split('\n\n', 1)[0]
            base = source_text.count('\n', 0, match.end()) + 1
            for i, line in enumerate(body.splitlines()):
                case = re.fullmatch(r'  -- site-case: (\w+) \| (.+)', line)
                if case:
                    key, ids = case[1], case[2].split()
                    require(set(ids) <= set(owners), f'{path}:{base+i}: unknown case owner')
                    require(i+1 < len(body.splitlines()) and body.splitlines()[i+1].startswith('  | '),
                            f'{path}:{base+i}: site case must annotate an equation')
                    loc = f'{path.relative_to(ROOT)}#L{base+i+1}'
                    records.append(Entry(f'{path.stem}.{name}.{key}', phase, 'scheduled clause', key, loc, ids, []))
            found = True
        require(found, f'{path}: register the scheduler with a stage and spec owners')

    # The archive has its own authority and never supplies current clause coverage.
    historic_claims = set()
    for line in (SPIKE / 'Rules.md').read_text().splitlines():
        if m := re.match(r'\[`([^`]+)`\].*? \| \[`([^`]+)`\]\((\w+)\.lean#L\d+\)', line):
            historic_claims.add((m[1], 'Ground.' + m[2], m[3]))
    bound_archive = set()
    archive = (SPIKE / 'Transformations.lean').read_text().splitlines()
    for i, line in enumerate(archive):
        if line.startswith('-- port: '):
            phase, kind = line.removeprefix('-- port: ').split(' | ')
            decl = DECL.match(archive[i+1])
            require(decl, f'missing port binding at line {i+1}')
            source = f'spikes/rule-derivations/Transformations.lean#L{i+2}'
            records.append(Entry('port.' + decl[1], phase, 'port ' + kind, decl[1], source, [], []))
            continue
        if not line.startswith(('bind_transform ', 'bind_stage ')):
            continue
        how, target, _, original, _, op = line.split()
        match = re.fullmatch(r'-- site: (.+) \| (.+)', archive[i-1])
        require(match, f'missing archive ownership for {target}')
        phase, owners = match[1], match[2].split()
        name = target.removeprefix('Ground.Transforms.')
        module, decl = name.split('.')
        source, _ = locations(SPIKE / f'{module}.lean')[decl]
        if how == 'bind_transform':
            bound_archive.update((o, original, module) for o in owners)
        kind = 'stage decision' if how == 'bind_stage' else 'proof' if op == '"evidence"' else 'observation'
        records.append(Entry('spike.' + name, phase, 'spike ' + kind, op.strip('"'), source, owners, []))
    require(bound_archive == historic_claims, 'spike bindings must match the original scoped rule inventory')

    for step, owners in read(ROOT / 'lean/source.json')['steps'].items():
        records.append(Entry('source.' + step, 'Source elaboration', 'translation trace', step,
                             'lean/Reference/Source.lean', owners, []))
    names = [r.name for r in records]
    require(len(names) == len(set(names)), 'duplicate transformation ID')
    for entry in records:
        require(bool(entry.owners) != entry.kind.startswith('port ') and set(entry.owners) <= rules.keys(),
                f'{entry.name}: missing or unknown rule')
    return sorted(records, key=lambda r: (r.stage, r.name)), rules


def anchor(prefix, name):
    # GitHub anchors for 'compare <' and 'compare >' must be distinct.
    return prefix + '-' + ''.join(c.lower() if c.isascii() and c.isalnum() else
                                  '-' if c == '.' else f'_{ord(c):x}_' for c in name)


def rule_target(key, location):
    # Design and Lean changes land on separate PRs. Lines above a rule
    # can move independently of this generated file.
    chapter = location.rsplit('#L', 1)[0]
    return f"{chapter}#:~:text={quote(f'r[{key}]', safe='')}"


def table(entries, rules):
    by_rule = defaultdict(list)
    for row in entries:
        for key in row.owners:
            by_rule[key].append(row)
    require(len({anchor('r', k) for k in by_rule}) == len(by_rule), 'duplicate rule anchor')
    require(len({anchor('t', r.name) for r in entries}) == len(entries), 'duplicate transformation anchor')
    lines = ['# Rule and transformation index', '',
             'Generated by `python3 .github/scripts/transform_index.py --write`. '
             'Select a transformation to see its stage, source and all owners. '
             'A dagger marks a superseded clause. Spike entries and source trace labels carry their own status.', '',
             '## By spec rule', '', '| English rule | Transformations by stage |', '| --- | --- |']
    for key, rows in sorted(by_rule.items()):
        stages = defaultdict(list)
        for row in rows:
            text = row.name + ('†' if key in row.prior else '')
            stages[row.stage].append(f'[{text}](#{anchor("t",row.name)})')
        stages = '<br>'.join(f'**{s}** ' + ', '.join(rs) for s, rs in stages.items())
        lines.append(f'| <a id="{anchor("r",key)}"></a>[{key}](../../../{rule_target(key, rules[key])}) | {stages} |')
    lines += ['', '## By transformation', '']
    for stage in sorted({r.stage for r in entries}):
        lines += [f'### {stage}', '', '| Transformation and source | Kind | Operation | Owning spec rules |', '| --- | --- | --- | --- |']
        for row in entries:
            if row.stage != stage:
                continue
            owners = ', '.join(f'[{k}{"†" if k in row.prior else ""}](#{anchor("r",k)})' for k in row.owners)
            lines.append(f'| <a id="{anchor("t",row.name)}"></a>[{row.name}](../../../{row.source}) | '
                         f'{row.kind} | `{row.operation}` | {owners or "Whole-port certificate open"} |')
        lines.append('')
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    queries = parser.add_mutually_exclusive_group()
    queries.add_argument('--rule', metavar='ID')
    queries.add_argument('--transform', metavar='ID')
    queries.add_argument('--stage', metavar='NAME')
    queries.add_argument('--operation', metavar='LEAN_NAME')
    queries.add_argument('--check', action='store_true')
    queries.add_argument('--write', action='store_true')
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    rows, rules = inventory()
    if args.write or args.check:
        page = table(rows, rules)
        if args.write:
            PAGE.write_text(page)
        else:
            require(PAGE.read_text() == page, 'stale transformation index; run transform_index.py --write')
        print(f'{len(rows)} indexed entries with {len({k for r in rows for k in r.owners})} owning rules')
        return
    if args.rule:
        if args.rule not in rules:
            parser.error(f'unknown rule {args.rule}')
        rows = [r for r in rows if args.rule in r.owners]
    if args.transform:
        rows = [r for r in rows if r.name == args.transform]
        if not rows:
            parser.error(f'unknown transformation {args.transform}')
    if args.operation:
        rows = [r for r in rows if r.operation == args.operation]
        if not rows:
            parser.error(f'unknown operation {args.operation}')
    if args.stage:
        rows = [r for r in rows if r.stage.casefold() == args.stage.casefold()]
        if not rows:
            parser.error(f'unknown stage {args.stage}')
    if args.json:
        print(json.dumps([asdict(r) for r in rows], indent=2))
    else:
        if args.rule:
            print(f"{args.rule} | {rules[args.rule].replace('#L', ':')}")
        for r in rows:
            owners = ', '.join(k + (' (prior)' if k in r.prior else '') for k in r.owners)
            print(f'{r.stage} | {r.name} | {r.kind} | {r.operation} | {owners or "Whole-port certificate open"} | {r.source}')
        if not rows:
            print('No transformations registered for this rule.')


if __name__ == '__main__':
    main()
