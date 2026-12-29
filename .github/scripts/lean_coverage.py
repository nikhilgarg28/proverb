"""Audit the joins between rules, Lean declarations, witnesses and stage runs."""
import argparse
from collections import Counter
import hashlib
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
CLAUSES = VALIDITY + 'clauses.json'
REFERENCES = VALIDITY + 'references.json'
RETIREMENTS = VALIDITY + 'retirements.json'
INTERACTIONS = VALIDITY + 'interactions.json'
INFRASTRUCTURE = {VALIDITY + file for file in ('Stage.lean', 'Traversal.lean', 'Transform.lean')}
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


def rules(text, unmarked=None):
    """Cover all clauses up to the next heading or rule, including fenced examples."""
    # Named markers use string keys. A section outside any marker uses
    # its first line number so unnumbered revisions stay reviewable too.
    result, fence, key = {1: []}, None, 1
    for number, line in enumerate(text.splitlines(), 1):
        if not fence:
            match = re.fullmatch(r'r\[([^\]]+)\]', line)
            if match:
                key = match[1]
                require(key not in result, f'duplicate rule {key}')
                result[key] = []
                continue
            if re.match(r'^#{1,6}(?:\s|$)', line):
                key = number
                result[key] = []
        marker = re.match(r'^(?:```+|~~~+)', line)
        if marker and fence is None:
            fence = marker[0]
        elif fence and line.startswith(fence) and not line[len(fence):].strip():
            fence = None
        result[key].append(line.rstrip())
    blocks = {k: '\n'.join(lines).strip() for k, lines in result.items()}
    if unmarked is not None:
        unmarked.update({k: v for k, v in blocks.items() if isinstance(k, int) and v})
    return {k: v for k, v in blocks.items() if isinstance(k, str)}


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


def attach_retirements(index, retirements):
    """Retain old markers whose whole rule an accepted amendment removed."""
    for entry in retirements:
        require(entry.keys() in ({'rules', 'authority'}, {'rules', 'authority', 'otherRevisions'})
                and entry['rules'],
                'expected a retirement with affected rules and authority')
        anchor = entry['authority']
        other = entry.get('otherRevisions', {})
        require(isinstance(other, dict) and other.keys() <= entry['rules'].keys(),
                'unexpected retirement revision')
        for key, accepted in entry['rules'].items():
            require(key in index and 'retirement' not in index[key],
                    f'{key}: unknown or duplicate retirement')
            row = index[key]
            revisions = row.get('revisions', [])
            # A removed marker can also have earlier or consequential
            # amendments. Pin those rows so a new one forces review.
            extra = [r for r in revisions if r != anchor]
            require(current_authority(anchor, revisions)
                    and (f'`{key}`' in anchor.get('passage', '') or 'revision' in anchor)
                    and revisions.count(anchor) <= 1 and extra == other.get(key, []),
                    f'{key}: review changed retirement authority')
            require(not row.get('parts') and not row.get('stale'),
                    f'{key}: cannot retire a current or stale claim')
            row['retirement'] = dict(authority=anchor, accepted=accepted)
            if revisions:
                row['unreviewedRevisions'] = []


def attach_references(index, entries):
    """Pin a reviewed incorporation by reference without accepting the cited proposal."""
    for entry in entries:
        require(entry.keys() == {'source', 'authority', 'rules'} and entry['rules']
                and re.fullmatch(r'[0-9]{4}', entry['source']),
                'expected a source RFC, authority and referenced rules')
        anchor = entry['authority']
        require(anchor.keys() == {'rfc', 'via', 'passage'} and anchor['via'] in index
                and anchor['rfc'] != entry['source'], 'invalid reference authority')
        design = accepted_design(anchor['rfc'], anchor['via'])
        passage = ' '.join(anchor['passage'].split())
        require(re.search(rf"\bRFC {entry['source']}\b", passage) and design.count(passage) == 1,
                f"{anchor['via']}: review changed reference authority")
        for key, text in entry['rules'].items():
            require(key in index and 'reference' not in index[key] and 'retirement' not in index[key],
                    f'{key}: unknown, duplicate or retired reference')
            require(text and ' '.join(index[key]['english'].split()) == text,
                    f'{key}: review changed referenced rule')
            index[key]['reference'] = dict(source=entry['source'], authority=anchor)


CURRENT_GROUPS = {'accepted RFC', 'legacy', 'by reference'}


def attach_provenance(index, records):
    """Retain open changes alongside the previous basis for the same ID."""
    require(records.keys() == index.keys(),
            f'xtask and coverage rule sets differ: {sorted(records.keys() ^ index.keys())}')
    counts = Counter()
    for key, record in records.items():
        statuses = set(record['rfcs'].values())
        if 'retirement' in index[key]:
            basis = sorted(n for n, status in record['rfcs'].items() if status == 'accepted')
            require(basis == index[key]['retirement']['accepted'],
                    f'{key}: accepted RFCs changed since retirement review')
            group = 'historical'
        elif 'reference' in index[key]:
            ref = index[key]['reference']
            via = records[ref['authority']['via']]
            require(record['rfcs'] == {ref['source']: 'proposed'} and not record['legacy']
                    and via['rfcs'].get(ref['authority']['rfc']) == 'accepted',
                    f'{key}: review changed reference basis')
            group = 'by reference'
        elif 'accepted' in statuses:
            group = 'accepted RFC'
        elif record['legacy']:
            group = 'legacy'
        elif 'superseded' in statuses:
            group = 'historical'
        else:
            require(statuses & {'draft', 'proposed'}, f'{key}: missing RFC provenance')
            group = 'proposal only'
        counts[group] += 1
        pending = bool(statuses & {'draft', 'proposed'})
        if pending and group != 'proposal only':
            counts['also pending'] += 1
        index[key]['provenance'] = dict(record, group=group, pending=pending)
    return (f"Rules with accepted RFC rows: {counts['accepted RFC']}. "
            f"Legacy without accepted rows: {counts['legacy']}. Historical: {counts['historical']}. "
            f"Required by reference: {counts['by reference']}. "
            f"Proposal only: {counts['proposal only']}. "
            f"Another {counts['also pending']} IDs also have pending RFC rows. "
            "Prior authority and open decisions still need review.")


def current_claim_counts(index):
    """Count each current ID once, including IDs awaiting their first claim."""
    current = [row for row in index.values()
               if row['provenance']['group'] in CURRENT_GROUPS]
    started = sum(bool(row.get('parts')) and not row.get('stale') for row in current)
    return started, len(current)


def accepted_design(number, key):
    """Find the design section of an accepted RFC whose Rules table names this ID."""
    require(isinstance(number, str) and re.fullmatch(r'[0-9]{4}', number),
            f'{key}: expected a four-digit RFC number')
    paths = list((ROOT / 'design/rfcs').glob(f'{number}-*.md'))
    if len(paths) != 1:
        return ''
    text = paths[0].read_text()
    if not re.search(r'^- \*\*Status:\*\* accepted\s*$', text, re.M):
        return ''
    sections = re.split(r'^## (.+)\n', text, flags=re.M)
    bodies = dict(zip(sections[1::2], sections[2::2]))
    if not re.search(r'^\|\s*`' + re.escape(key) + r'`\s*\|', bodies.get('Rules', ''), re.M):
        return ''
    return ' '.join(bodies.get('Design', '').split())


def revision_sources():
    """Locate both inline amendments and the chapters governed by accepted RFCs."""
    accepted = {}
    for path in sorted((ROOT / 'design/rfcs').glob('[0-9][0-9][0-9][0-9]-*.md')):
        text = path.read_text()
        if not re.search(r'^- \*\*Status:\*\* accepted\s*$', text, re.M):
            continue
        number = path.name[:4]
        accepted[number] = path.name
        yield path, text, number, False

    # The chapter number need not be the RFC number. Look at the
    # attribution at its start, never a reference in a later paragraph.
    for path in sorted((ROOT / 'spec').glob('*.md')):
        text = path.read_text()
        if not re.search(r'^\|\s*(?:Existing rule|Current rule|Rule)\s*\|', text, re.M):
            continue
        title = re.match(r'^# [^\n]*\(RFC (\d{4})\)\s*$', text, re.M)
        intro = re.sub(r'^# [^\n]*\n', '', text).lstrip()
        lead = re.match(r'(?:These rules are from )?\[RFC (\d{4})\]', intro)
        if not (title or lead):
            continue
        number = (title or lead)[1]
        if number in accepted and f'[RFC {number}](../design/rfcs/{accepted[number]})' in intro.split('\n\n')[0]:
            yield path, text, number, True


def revision_rows():
    """Preserve accepted amendment tables, including rows with no rule marker."""
    for path, text, number, chapter in revision_sources():
        divider = re.compile(r'\|(?:\s*:?-+:?\s*\|)+')
        column = fence = None
        lines = text.splitlines()
        for line, raw in enumerate(lines, 1):
            row = raw.strip()
            if fence:
                if row.startswith(fence) and not row[len(fence):].strip():
                    fence = None
                continue
            if marker := re.match(r'^(?:```+|~~~+)', row):
                fence = marker[0]
                column = None
                continue
            if not (row.startswith('|') and row.endswith('|')):
                column = None
                continue
            # The heading varies by RFC. Match the amendment column, excluding
            # example tables, decision logs and the optional attribution column.
            # Some chapters have unescaped pipes inside inline code.
            cells = [c.strip() for c in re.split(r'(?<!\\)\|(?=(?:[^`]*`[^`]*`)*[^`]*$)', row[1:-1])]
            if line < len(lines) and divider.fullmatch(lines[line].strip()):
                column = None
                if cells[0] == 'Rule':
                    column = next((i for i, label in enumerate(cells)
                                   if label in ('Revision', 'Change')), None)
                elif cells[:2] in (['Existing rule', 'Change on acceptance'],
                                   ['Current rule', 'Becomes']):
                    column = 1
                continue
            if column is None or divider.fullmatch(row):
                continue
            require(column < len(cells) and cells[column], f'{path}:{line}: missing amendment')
            ids = re.findall(r'`([a-z0-9-]+(?:\.[a-z0-9-]+)+)`', cells[0])
            if chapter:
                anchor = dict(rfc=number, chapter=str(path.relative_to(ROOT)), passage=' '.join(row.split()))
            else:
                anchor = dict(rfc=number, revision=' '.join(cells[column].split()))
            yield f'{path.relative_to(ROOT)}:{line}', raw, ids, anchor


def current_authority(anchor, revisions=None):
    """Check a governing chapter passage or the exact revision of this rule."""
    if isinstance(anchor, dict) and anchor.keys() == {'rfc', 'revision'}:
        require(re.fullmatch(r'[0-9]{4}', anchor['rfc']) and anchor['revision'].strip(),
                'invalid governing revision')
        expected = dict(anchor, revision=' '.join(anchor['revision'].split()))
        return revisions is not None and revisions.count(expected) == 1
    require(isinstance(anchor, dict) and anchor.keys() == {'rfc', 'chapter', 'passage'}
            and re.fullmatch(r'[0-9]{4}', anchor['rfc'])
            and re.fullmatch(r'spec/[a-zA-Z0-9-]+\.md', anchor['chapter'])
            and anchor['passage'].strip(), 'invalid governing passage')
    chapter = ROOT / anchor['chapter']
    rfcs = list((ROOT / 'design/rfcs').glob(anchor['rfc'] + '-*.md'))
    if not chapter.is_file() or len(rfcs) != 1:
        return False
    rfc, = rfcs
    source = ' '.join(chapter.read_text().split())
    link = f"[RFC {anchor['rfc']}](../design/rfcs/{rfc.name})"
    passage = ' '.join(anchor['passage'].split())
    # The literal row could still be present inside an example or a
    # different table. Require the same amendment under this rule.
    if passage.startswith('|') and passage.endswith('|'):
        if revisions is None:
            revisions = [a for _, _, _, a in revision_rows()]
        if revisions.count(dict(anchor, passage=passage)) != 1:
            return False
    return (link in source and source.count(passage) == 1
            and bool(re.search(r'^- \*\*Status:\*\* accepted\s*$', rfc.read_text(), re.M)))


def decided_examples(key, other):
    """A decision may add examples without changing the rule's English.

    Require the exact reviewed inputs. A negative test may have existed
    under the same path with different source before the design change.
    """
    slug = other['decision']
    files = other['sha256']
    require(isinstance(slug, str) and re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*', slug)
            and isinstance(files, dict) and files.keys() == other['witnesses'].keys()
            and all(re.fullmatch(r'litmus/(?:[\w-]+/)*[\w-]+\.(?:accept|reject)\.prvb', name)
                    and isinstance(digest, str) and re.fullmatch(r'[0-9a-f]{64}', digest)
                    for name, digest in files.items()),
            f'{key}: invalid companion example list')
    decision = ROOT / 'design/decisions' / (slug + '.md')
    if not decision.exists():
        return False
    text = decision.read_text()
    fields = dict(re.findall(r'^- \*\*([^*]+):\*\* (.+)$', text, re.M))
    require(text.startswith('# ') and 'PROVISIONAL' not in text.splitlines()[0]
            and 'Superseded by' not in fields and fields.get('Source', '').strip()
            and f'`{key}`' in fields.get('Rules or area', ''),
            f'{key}: companion decision must be current and name this rule')
    for name, digest in files.items():
        path = ROOT / name
        require(f'(../../{name})' in fields.get('Recorded in', '') and path.is_file()
                and hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                f'{key}: companion decision must cite the reviewed example {name}')
    return True


def package_replacement(key, record, accepted):
    """Pin both sides of a package verdict change to the reviewed inputs."""
    other = record['companion']
    old, new = other['replaces'], other['sha256']
    require(isinstance(old, dict) and old and isinstance(new, dict)
            and new.keys() == other['witnesses'].keys()
            and old.keys().isdisjoint(new)
            and old.keys().isdisjoint(record['witnesses'])
            and old.keys().isdisjoint(record.get('resolutionRejections', {})),
            f'{key}: invalid package replacement sets')
    for files, active in [(old, not accepted), (new, accepted)]:
        for name, digest in files.items():
            require(re.fullmatch(r'litmus-packages/(?:[\w-]+/)*[\w-]+\.(?:accept|reject)\.json', name)
                    and isinstance(digest, str) and re.fullmatch(r'[0-9a-f]{64}', digest),
                    f'{key}: invalid replacement package or digest')
            path = ROOT / name
            if active:
                require(path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                        f'{key}: reviewed package missing or changed: {name}')
            else:
                require(not path.exists(), f'{key}: package belongs to the other revision: {name}')


def active_review(key, record):
    """Keep a shared proof set across a design PR and its implementation.

    Only the cited English and additional examples can differ. Select the
    revision by accepted authority, never by which quotation or examples
    happen to match. Ordinary completeness checks still apply in full.
    """
    if 'companion' not in record:
        return record
    other = record['companion']
    fields = {'decision', 'part', 'sha256', 'witnesses'}
    replaces = isinstance(other, dict) and other.keys() == fields | {'replaces', 'complete'}
    examples = replaces or isinstance(other, dict) and other.keys() == fields
    rfc = {'rfc', 'part', 'quote', 'witnesses'}
    packages = isinstance(other, dict) and other.keys() == rfc | {'complete', 'replaces', 'sha256'}
    closes = packages or isinstance(other, dict) and other.keys() == rfc | {'complete'}
    require(isinstance(other, dict) and (examples or closes or other.keys() == rfc)
            and ('open' if replaces or closes else 'complete') in record
            and (not closes or ('complete' not in record and isinstance(other['complete'], str)
                                and other['complete'].strip()))
            and isinstance(record.get('witnesses'), dict)
            and type(other['part']) is int and 0 <= other['part'] < len(record.get('parts', []))
            and (examples or isinstance(other['quote'], str) and other['quote'].strip()),
            f'{key}: invalid companion review')
    part = record['parts'][other['part']]
    extra = other['witnesses']
    require(isinstance(extra, dict) and extra and set(extra).isdisjoint(record['witnesses'])
            and set(extra.values()) <= set(part['proofs']) and 'rfc' not in part,
            f'{key}: companion witnesses must cite this clause and extend the base set')
    review = {k: v for k, v in record.items() if k != 'companion'}
    if examples:
        decided = decided_examples(key, other)
        if replaces:
            # A corrected fixture can close an open review only on the
            # companion revision. Never credit its proof to the old source.
            old = other['replaces']
            require('complete' not in record and isinstance(other['complete'], str)
                    and other['complete'].strip() and isinstance(old, dict) and old
                    and old.keys() <= extra.keys() and old.keys().isdisjoint(record.get('resolutionRejections', {}))
                    and all(isinstance(d, str) and re.fullmatch(r'[0-9a-f]{64}', d)
                            and d != other['sha256'][p] for p, d in old.items()),
                    f'{key}: invalid replacement review')
            if decided:
                del review['open']
                review['complete'] = other['complete']
            else:
                for path, digest in old.items():
                    source = ROOT / path
                    require(source.is_file() and hashlib.sha256(source.read_bytes()).hexdigest() == digest,
                            f'{key}: disputed example changed without its decision: {path}')
        if decided:
            review['witnesses'] = {**record['witnesses'], **extra}
        return review
    number = other['rfc']
    accepted = bool(accepted_design(number, key))
    if not accepted:
        require(not list((ROOT / 'design/rfcs').glob(f'{number}-*.md')),
                f'{key}: companion RFC must be accepted and name this rule')
    if packages:
        package_replacement(key, record, accepted)
    if not accepted:
        return review
    # A later RFC can settle a previously underspecified premise. Its
    # judgment covers the new rule only after acceptance and the ordinary
    # checks of every quotation, amendment and example below.
    if closes:
        del review['open']
        review['complete'] = other['complete']
    review['parts'] = list(record['parts'])
    review['parts'][other['part']] = dict(part, quote=other['quote'])
    review['witnesses'] = {**record['witnesses'], **extra}
    return review


def single_file_conflicts():
    """Find opposite verdicts for identical annotated single-file inputs.

    This is a sufficient test, not a lexer. Leave possible quoted markers
    intact. Strings are single-line in chapter 30. Package manifests and
    target-dependent harnesses are outside this comparison.
    """
    programs = {}
    for path in sorted((ROOT / 'litmus').rglob('*.prvb')):
        if not path.name.endswith(('.accept.prvb', '.reject.prvb')):
            continue
        source = path.read_text()
        lines = []
        for line in source.split('\n'):
            before, marker, _ = line.partition('//~')
            if marker and '"' not in before and "'" not in before:
                line = before
            if line.rstrip():
                lines.append(line.rstrip())
        if not lines:
            continue
        rules = {key.strip() for line in re.findall(r'^//~ spec: (.*)$', source, re.M)
                 for key in line.split(',')}
        verdicts = programs.setdefault(tuple(lines), {'accept': [], 'reject': []})
        verdicts[path.suffixes[-2][1:]].append((str(path.relative_to(ROOT)), rules))
    for cases in programs.values():
        for yes, accepted in cases['accept']:
            for no, rejected in cases['reject']:
                yield (yes, no), accepted | rejected


def semantic_witnesses(records):
    """Collect directly attributed, decided source and package fixtures for reviewed mappings."""
    cases = {key: set() for key, record in records.items() if 'witnesses' in record}
    if cases:
        for path in (ROOT / 'litmus').rglob('*.prvb'):
            if not path.name.endswith(('.accept.prvb', '.reject.prvb')):
                continue
            for line in re.findall(r'^//~ spec: (.*)$', path.read_text(), re.M):
                for key in map(str.strip, line.split(',')):
                    if key in cases:
                        cases[key].add(str(path.relative_to(ROOT)))
        for path in (ROOT / 'litmus-packages').rglob('*.json'):
            if not path.name.endswith(('.accept.json', '.reject.json')):
                continue
            for key in json.loads(path.read_text())['spec']:
                if key in cases:
                    cases[key].add(str(path.relative_to(ROOT)))
    return cases


def attach_clauses(index, audit, records, changed):
    """Locate each scoped claim and leave all unmatched prose visible."""
    edges = Counter((key, Path(path).stem + '.' + row['name'])
                    for path, rows in audit.items() if path.startswith(VALIDITY)
                    for row in rows if row['kind'] == 'theorem'
                    for key in row.get('rules', []))
    require(records.keys() <= index.keys(), f'unknown clause IDs {sorted(records.keys() - index.keys())}')
    amendments = {}
    for _, _, keys, anchor in revision_rows():
        for key in keys:
            amendments.setdefault(key, []).append(anchor)
    unused = set(edges)
    previous = json.loads(changed.get(CLAUSES) or '{}')
    witnesses = semantic_witnesses(records)
    conflicts = {}
    for pair, keys in single_file_conflicts():
        for key in keys:
            conflicts.setdefault(key, []).append(pair)
    for key, row in index.items():
        record = active_review(key, records.get(key, {}))
        row.pop('conflictingExamples', None)
        row.pop('disputedExamples', None)
        if key in conflicts:
            row['conflictingExamples'] = conflicts[key]
            require('complete' not in record,
                    f'{key}: opposite verdicts for identical source in {conflicts[key]}')
        body = ' '.join(row['english'].split())
        revisions = amendments.get(key, [])
        if revisions:
            row['revisions'] = revisions
            row['unreviewedRevisions'] = list(revisions)
        else:
            row.pop('revisions', None)
            row.pop('unreviewedRevisions', None)
        row['unmapped'] = [body]
        if key not in records:
            continue
        unchanged = CLAUSES not in changed or previous.get(key) == records[key]
        review = 'complete' if 'complete' in record else 'open'
        require(record.keys() - {'witnesses', 'resolutionRejections'} == {'parts', review}
                and record[review].strip() and record['parts'],
                f'{key}: describe the claim and remaining obligations')
        early = record.get('resolutionRejections', {})
        require(isinstance(early, dict) and ('resolutionRejections' not in record or (early and key in witnesses)),
                f'{key}: resolution rejections require a semantic witness map')
        if key in witnesses:
            mapped = record['witnesses']
            disputed = set()
            if review == 'open' and 'companion' in records[key]:
                disputed = set(records[key]['companion'].get('replaces', {}))
                if disputed:
                    row['disputedExamples'] = sorted(disputed)
            require(isinstance(mapped, dict) and mapped and set(mapped).isdisjoint(early)
                    and set(mapped) | set(early) | disputed == witnesses[key],
                    f'{key}: semantic witnesses differ from attributed litmus cases')
            # Files with only an earlier resolution error cannot witness
            # typing or execution. Pin the exact expected error to the file.
            for path, diagnostic in early.items():
                require(path.endswith('.reject.prvb') and isinstance(diagnostic, str)
                        and re.fullmatch(r'error\[P01\d\d\]: .+', diagnostic)
                        and re.findall(r'//~ (error[^\n]*)', (ROOT / path).read_text()) == [diagnostic],
                        f'{key}: review earlier resolution rejection in {path}')
            if early:
                row['resolutionRejections'] = early
            cited = {proof for part in record['parts'] for proof in part['proofs']}
            require(all(proof in cited for proof in mapped.values()), f'{key}: uncited witness theorem')
            row['witnesses'] = mapped
        row[review] = record[review]
        row['parts'] = record['parts']
        spans = {}
        for part in record['parts']:
            require(part.keys() - {'revisedBy', 'exhaustive', 'rfc', 'authority'} == {'quote', 'scope', 'proofs'} and part['scope'].strip()
                    and part['proofs'] and part['quote'].strip(), f'{key}: incomplete clause')
            if 'exhaustive' in part:
                require(isinstance(part['exhaustive'], str) and part['exhaustive'].strip()
                        and 'revisedBy' not in part, f'{key}: justify the exhaustive scope')
            if 'revisedBy' in part:
                ref = part['revisedBy']
                require(ref in index and ref != key, f'{key}: invalid replacement rule {ref}')
            for proof in part['proofs']:
                require(edges[key, proof] == 1, f'{key}: missing or ambiguous theorem {proof}')
                unused.discard((key, proof))
            quote = ' '.join(part['quote'].split())
            source = part.get('rfc')
            english = accepted_design(source, key) if 'rfc' in part else body
            start = english.find(quote)
            anchors = part.get('authority', [])
            if not isinstance(anchors, list):
                anchors = [anchors]
            require('authority' not in part or anchors, f'{key}: empty authority list')
            current = True
            for anchor in anchors:
                if not current_authority(anchor, revisions):
                    current = False
                else:
                    field = 'revision' if 'revision' in anchor else 'passage'
                    cited = {**anchor, field: ' '.join(anchor[field].split())}
                    if cited in row.get('unreviewedRevisions', []):
                        row['unreviewedRevisions'].remove(cited)
            if not current or start < 0 or english.find(quote, start + 1) >= 0:
                # Design-only edits may invalidate a citation before a build
                # updates it. Keep the gap visible across subsequent runs.
                require(unchanged,
                        f'{key}: quote missing or ambiguous, or governing passage changed: {quote}')
                row['stale'] = True
            else:
                spans.setdefault(source, []).append((start, start + len(quote)))
        # A new amendment leaves the old paragraph and all its citations
        # intact. A whole-rule review must explicitly account for that row.
        pending = row.get('unreviewedRevisions')
        if review == 'complete' and pending:
            require(unchanged,
                    f'{key}: review accepted amendments before claiming coverage: {pending}')
            row['stale'] = True
        if row.get('stale'):
            continue
        for intervals in spans.values():
            ordered = sorted(intervals)
            require(all(b <= c for (_, b), (c, _) in zip(ordered, ordered[1:])),
                    f'{key}: overlapping quotes')
        rest, end = [], 0
        for start, finish in sorted(spans.get(None, [])):
            rest.append(body[end:start].strip())
            end = finish
        rest.append(body[end:].strip())
        row['unmapped'] = [text for text in rest if text]
        row['prior'] = [part for part in record['parts'] if 'revisedBy' in part]
        row['parts'] = [part for part in record['parts'] if 'revisedBy' not in part]
        if review == 'complete':
            require(not row['unmapped'] and not row['prior'] and all('exhaustive' in p for p in row['parts']),
                    f'{key}: whole-rule review requires exhaustive current coverage of all text')
    require(not unused, f'validity theorems missing clause scope: {sorted(unused)}')


def attach_interactions(index, families):
    """Attach separately reviewed joint obligations to the same per-rule report."""
    for row in index.values():
        row['clauseCoverage'] = ('stale' if row.get('stale') else
                                 'complete' if row.get('complete') else
                                 'partial' if row.get('parts') else 'unstarted')
        row['interactions'] = {}
    for decision, family in families.items():
        rules = set(family['rules'])
        require(len(rules) == len(family['rules']) and len(rules) >= 2 and rules <= index.keys()
                and family['open'].strip(), f'{decision}: invalid joint obligation')
        for key in rules:
            index[key]['interactions'][decision] = {'open': family['open'], 'evidence': []}
        for item in family['evidence']:
            keys = set(item['rules'])
            require(len(keys) == len(item['rules']) and len(keys) >= 2 and keys <= rules
                    and item['scope'].strip(), f'{decision}: invalid interaction scope')
            require(item.get('result', 'scoped') in ('scoped', 'conflict'),
                    f'{decision}: unknown interaction result')
            # A changed English anchor invalidates the joint claim for every participant.
            if any(index[k].get('stale') for k in keys):
                continue
            for k in keys:
                require(any(item['proof'] in part['proofs'] for part in index[k].get('parts', [])),
                        f"{decision}: {item['proof']} lacks current clause evidence for {k}")
            for k in keys:
                index[k]['interactions'][decision]['evidence'].append(item)
    for key, row in index.items():
        require(row['clauseCoverage'] not in {'partial', 'complete'} or row['interactions'],
                f'{key}: identify the decisions this rule constrains')
        evidence = [item for f in row['interactions'].values() for item in f['evidence']]
        row['jointCoverage'] = ('conflict' if any(item.get('result') == 'conflict' for item in evidence)
                                else 'scoped' if evidence
                                else 'pending' if row['interactions'] else 'unassessed')


def surrounding(index):
    """Find review leads, not necessarily additional normative clauses."""
    sections = {}
    for path in [*sorted((ROOT / 'spec').rglob('*.md')), ROOT / 'design/TRUST.md']:
        blocks = {}
        text = path.read_text()
        if path.name == 'TRUST.md':
            blocks[1] = text
        else:
            rules(text, blocks)
        for line, body in blocks.items():
            # Keep headings attached to their prose. Skip empty headings.
            if not any(s.strip() and not re.match(r'^#{1,6}(?:\s|$)', s) for s in body.splitlines()):
                continue
            key = f'{path.relative_to(ROOT)}:{line}'
            refs = sorted(set(re.findall(r'\b(?:[a-z0-9-]+\.)+[a-z0-9-]+\b', body)) & index.keys())
            sections[key] = {'english': body, 'mentions': refs}
            for ref in refs:
                index[ref].setdefault('surrounding', []).append(key)
    for key, body, ids, anchor in revision_rows():
        refs = sorted(index.keys() & set(ids))
        sections[key] = {'english': body, 'mentions': refs, 'authority': anchor}
        for ref in refs:
            index[ref].setdefault('surrounding', []).append(key)
    return sections


def inventory(changed):
    index = {}
    for path in sorted((ROOT / 'spec').rglob('*.md')):
        for key, body in rules(path.read_text()).items():
            require(key not in index, f'duplicate rule {key}')
            index[key] = {'spec': str(path.relative_to(ROOT)), 'english': body,
                          'definitions': [], 'steps': [], 'litmus': []}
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
    attach_clauses(index, audit, read(CLAUSES), changed)
    attach_retirements(index, read(RETIREMENTS))
    attach_references(index, read(REFERENCES))
    attach_interactions(index, read(INTERACTIONS))
    return index, audit


# Trace direct Core error labels and the local "bad" helper. An exact
# spelling is a review lead. It does not establish a semantic link.
CORE = 'lean/Proverb/CoreSpec/'
TOKEN = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"|[\w.\']+|:=|\S', re.S)
BLOCK = re.compile(r'/-|-/')
COMPUTED = '<computed>'


def core_labels(text):
    previous, last, pos, number = '', '', 0, 1
    while token := TOKEN.search(text, pos):
        number += text.count('\n', pos, token.start())
        word = token[0]
        if word == '/-':
            depth = 1
            for marker in BLOCK.finditer(text, token.end()):
                depth += 1 if marker[0] == '/-' else -1
                if not depth:
                    break
            if depth:
                break  # Incomplete source is diagnosed by Lean.
            pos = marker.end()
            number += text.count('\n', token.start(), pos)
            continue
        pos = token.end()
        if word.startswith('--'):
            continue
        direct = (last in ('err', 'CoreSpec.err', 'Proverb.CoreSpec.err') and previous != 'def')
        if direct or (previous, last) == ('rule', ':='):
            yield number, word[1:-1] if word.startswith('"') else COMPUTED
        elif last == 'bad' and re.fullmatch(r'"[a-z][\w.-]*\.[\w.-]+"', word):
            yield number, word[1:-1]
        previous, last = last, word
        number += word.count('\n')


def core_diagnostics(index, changed):
    sites = {}
    for file in sorted((ROOT / CORE).rglob('*.lean')):
        path = str(file.relative_to(ROOT))
        labels = list(core_labels(file.read_text()))
        if path in changed:
            # A design change can retire a rule before the build catches up.
            # Limit growth of unmatched sites within the edited Lean file.
            before = Counter(k for _, k in core_labels(changed[path]) if k not in index)
            extra = Counter(k for _, k in labels if k not in index) - before
            require(not extra, f'{path}: new Core labels without exact spec IDs: {dict(extra)}')
        for line, label in labels:
            entry = sites.setdefault(label, {'exactSpec': index.get(label, {}).get('spec'), 'sites': []})
            entry['sites'].append(f'{path}:{line}')
    return sites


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
    parser.add_argument('--surrounding', type=Path)
    parser.add_argument('--diagnostics', type=Path)
    parser.add_argument('--provenance', type=Path, help='output of cargo xtask rfcs --rules-json')
    args = parser.parse_args()
    changed = changes(args.base)
    index, audit = inventory(changed)
    labels = core_diagnostics(index, changed)
    dynamic = len(labels.get(COMPUTED, {}).get('sites', []))
    literals = {k: v for k, v in labels.items() if k != COMPUTED}
    unknown = sorted(k for k, v in literals.items() if not v['exactSpec'])
    sections = surrounding(index)
    defs = [d for rows in audit.values() for d in rows if d['kind'] == 'def']
    cited = sum('rules' in d for d in defs)
    plumbing = sum('plumbing' in d for d in defs)
    counts = Counter(field for row in index.values() for field in row if row[field])
    unlinked = sum(not (row.get('index') or row['definitions'] or row['litmus']
                          or row.get('judgments') or row.get('theorems'))
                   for row in index.values())
    proofs = validity_proofs(audit)
    proved_parts = {rule for proof in proofs for rule in proof['rules']}
    scopes = [r for r in index.values() if r.get('parts') and not r.get('stale')]
    stale = [k for k, r in index.items() if r.get('stale')]
    lines = ['### Lean reference coverage', '',
             f'{len(proofs)} scoped theorem declarations in the validity modules cite '
             f'{len(proved_parts)} rule IDs. {len(index) - len(proved_parts)} IDs have no such citation.',
             f"{sum(len(r['parts']) for r in scopes)} scoped claims on {len(scopes)} IDs. "
             f"{sum(len(r.get('prior', [])) for r in index.values())} prior claims set aside. "
             f"{sum(bool(r['unmapped']) for r in index.values())} IDs have unmapped text. "
             f"Stale claims excluded for {len(stale)} IDs. All claims need English review.",
             f"{len(sections)} unmarked sections, trust documents and accepted revision rows to classify separately.",
             f"{sum(len(r.get('unreviewedRevisions', [])) for r in index.values())} of "
             f"{sum(len(r.get('revisions', [])) for r in index.values())} accepted amendment "
             f"links to marked rules await review.",
             f"{len(index)} rules including proposals. {counts['index']} in RULES.tsv, "
             f"{counts['definitions']} with explicitly linked definitions, "
             f"{counts['steps']} linked to translation steps, {counts['litmus']} cited by selected litmus files.",
             f'These sets overlap. {unlinked} lack an explicit link in this inventory.',
             f"Of {len(defs)} recognized Lean definitions, {cited} cite rules, "
             f"{plumbing} explain bookkeeping and {len(defs) - cited - plumbing} are untagged.",
             f"Core error label scan: {sum(len(v['sites']) for v in literals.values())} literal sites, "
             f"{len(literals)} labels, {len(unknown)} without exact rule IDs. "
             f"Unmatched sites: {sum(len(labels[k]['sites']) for k in unknown)}. Computed arguments: {dynamic}.",
             'Links record partial evidence, never proof of the entire rule.', '']
    if unknown:
        lines.append(f"Review Core labels without exact IDs: {', '.join(unknown)}.")
    if stale:
        lines.append(f"Refresh English anchors for {', '.join(stale)}.")
    if args.provenance:
        lines.append(attach_provenance(index, read(args.provenance)))
        started, total = current_claim_counts(index)
        lines.append(f"{started} of {total} current rule IDs have a scoped claim. "
                     f"{total - started} await their first current claim.")
        current = [row for row in index.values() if row['provenance']['group'] in CURRENT_GROUPS]
        exhaustive = sum('exhaustive' in part for row in current if not row.get('stale')
                         for part in row.get('parts', []))
        completed = sum(row['clauseCoverage'] == 'complete' for row in current)
        joint = Counter(row['jointCoverage'] for row in current)
        lines.append(f"{exhaustive} quoted {'clause has' if exhaustive == 1 else 'clauses have'} an exhaustive formalization. "
                     f"{completed} current rule IDs have reviewed whole-clause coverage. "
                     f"Joint consistency: {joint['conflict']} participate in a proved conflict, "
                     f"{joint['scoped']} have scoped proofs, "
                     f"{joint['pending']} are assigned to open obligations without a joint proof, "
                     f"{joint['unassessed']} await assessment.")
        conflicts = {(name, item['proof'], tuple(sorted(item['rules'])))
                     for row in current if row['jointCoverage'] == 'conflict'
                     for name, family in row['interactions'].items() for item in family['evidence']
                     if item.get('result') == 'conflict'}
        for name, proof, rules in sorted(conflicts):
            lines.append(f"Conflicting requirements in {name} ({', '.join(rules)}). See {proof}.")
    for yes, no in sorted({pair for row in index.values() for pair in row.get('conflictingExamples', [])}):
        lines.append(f'Opposite verdicts on the same single-file source in {yes} and {no}.')
    for key, row in sorted(index.items()):
        for path in row.get('disputedExamples', []):
            lines.append(f'Whole-rule review of {key} remains open for the disputed example {path}.')
    if args.runs:
        lines += dashboard(index)
    if args.surrounding:
        args.surrounding.write_text(json.dumps(sections, indent=2) + '\n')
    if args.diagnostics:
        args.diagnostics.write_text(json.dumps(labels, indent=2, sort_keys=True) + '\n')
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
