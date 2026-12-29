import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
import lean_coverage as audit
import transform_index


class Coverage(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        edit = patch.object(audit, 'ROOT', self.root)
        edit.start()
        self.addCleanup(edit.stop)
        self.evidence = {'litmus': {}, 'steps': {}}

    def put(self, path, text):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        return path

    def test_spec_links_follow_the_rule_marker_across_design_edits(self):
        row = transform_index.Entry('check', 'Coherence', 'proof', 'check', 'Check.lean#L1', ['a.b'], [])
        first = transform_index.table([row], {'a.b': 'spec/a.md#L1'})
        moved = transform_index.table([row], {'a.b': 'spec/a.md#L95'})
        self.assertEqual(first, moved)
        self.assertIn('spec/a.md#:~:text=r%5Ba.b%5D', first)
        self.assertIn('Check.lean#L1', first)
        self.assertNotEqual(first, transform_index.table([row], {'a.b': 'spec/b.md#L1'}))

    def test_current_claim_counts(self):
        def row(group, **evidence):
            return dict(provenance=dict(group=group), **evidence)

        index = {
            'active': row('accepted RFC', parts=[{}, {}]),
            'old': row('legacy', prior=[{}]),
            'changed': row('legacy', parts=[{}], stale=True),
            'future': row('proposal only', parts=[{}]),
            'replaced': row('historical', parts=[{}]),
        }
        self.assertEqual(audit.current_claim_counts(index), (1, 3))

    def test_core_label_sites_ignore_comments_and_strings(self):
        source = r'''def err (rule detail : String) : CoreError := { rule, detail }
-- err "line.comment"
/- bad "outer.comment" /- err "nested.comment" -/ -/
def example := "quoted err \"example.literal\""
throw (err /- explanation -/
    "core.check.prim" s!"detail")
throw { rule := "test.other", detail := "x" }
bad "core.check.impl.founded" "detail"
bad "this is an ordinary message"
throw (CoreSpec.err rule "detail")
'''
        self.assertEqual(list(audit.core_labels(source)), [
            (6, 'core.check.prim'), (7, 'test.other'), (8, 'core.check.impl.founded'),
            (10, audit.COMPUTED)])

    def test_new_unmapped_error_or_computed_argument_breaks_the_audit(self):
        file = self.put(audit.CORE + 'Example.lean', 'err "a.rule" "detail"')
        index = {'a.rule': {'spec': 'spec/a.md'}}
        labels = audit.core_diagnostics(index, {file: ''})
        self.assertEqual(labels['a.rule'], {'exactSpec': 'spec/a.md', 'sites': [file + ':1']})
        for mutant in ('err "a.rul" "detail"', 'err label "detail"',
                       'throw { rule := "a.rule.variant" }', 'bad "a.unknown" "detail"'):
            self.put(file, mutant)
            with self.assertRaisesRegex(ValueError, 'without exact spec IDs'):
                audit.core_diagnostics(index, {file: ''})

    def test_unmatched_sites_remain_visible_and_cannot_grow(self):
        original = 'err "old.code" "detail"'
        file = self.put(audit.CORE + 'Check.lean', '-- shifted\n' + original)
        labels = audit.core_diagnostics({}, {file: original})
        self.assertEqual(labels['old.code'], {'exactSpec': None, 'sites': [file + ':2']})
        self.put(file, original + '\n' + original)
        with self.assertRaisesRegex(ValueError, 'old.code'):
            audit.core_diagnostics({}, {file: original})
        self.put(file, 'err "different.code" "detail"')
        with self.assertRaisesRegex(ValueError, 'different.code'):
            audit.core_diagnostics({}, {file: original})

    def test_new_rule_must_be_accounted_for_even_on_design_only_prs(self):
        rule = self.put('spec/a.md', 'r[a.b]\nAccept A.\n```\nr[not.a.rule]\n```\n')
        delta = {rule: ''}
        with self.assertRaisesRegex(ValueError, 'a.b: record'):
            audit.check_boundary(delta, self.evidence)
        note = '- Lean pending `a.b` — add a resolver rejection'
        issue = self.put('issues/a.md', note)
        audit.check_boundary({**delta, issue: ''}, self.evidence)
        # A stale entry cannot justify a subsequent change.
        with self.assertRaisesRegex(ValueError, 'a.b: record'):
            audit.check_boundary({rule: 'r[a.b]\nReject A.', issue: note}, self.evidence)

    def test_new_run_and_lost_selection(self):
        case = self.put('litmus/a/b.accept.prvb', '//~ run: f() => 1\n//~ run: f() => 2')
        delta = {case: '//~ run: f() => 1'}
        with self.assertRaisesRegex(ValueError, 'source witness'):
            audit.check_boundary(delta, self.evidence)
        before = {'litmus': {'a/b.accept.prvb': 'u8 u8'}, 'steps': {}}
        audit.check_boundary(delta, before)
        with self.assertRaisesRegex(ValueError, 'lost source litmus'):
            audit.check_boundary({audit.MANIFEST: json.dumps(before)}, self.evidence)

    def test_automatic_rejections_stop_at_modules_and_multiple_errors(self):
        case = 'interface Thing {} //~ error[P0017]: expected trait'
        self.assertTrue(audit.automatic(case))
        self.assertFalse(audit.automatic('// file: a.prvb\n' + case))
        self.assertFalse(audit.automatic(case + '\n' + case))

    def test_ungrounded_definition_and_unknown_citation(self):
        body = 'private partial def decide (x : Nat) := x'
        def check(text):
            index = {'a.b': {}}
            audit.link_file('A.lean', text, '', index)
            return index['a.b'].get('definitions')

        with self.assertRaisesRegex(ValueError, 'add -- spec'):
            check(body)
        with self.assertRaisesRegex(ValueError, 'unknown spec'):
            check('-- spec: a.c\n' + body)
        self.assertEqual(check('-- spec: a.b\n' + body), ['A.lean#decide'])
        self.assertFalse(check('-- plumbing: encode a result\n' + body))

    def test_reverse_index_keeps_untagged_definitions_and_disambiguates_lines(self):
        old = 'def f := 1'
        new = old + '\n-- plumbing: read bytes\n@[inline] private def f := 2'
        self.assertEqual(audit.link_file('A.lean', new, old, {}), [
            {'line': 1, 'kind': 'def', 'name': 'f'},
            {'line': 3, 'kind': 'def', 'name': 'f', 'plumbing': 'read bytes'}])
        with self.assertRaisesRegex(ValueError, 'add -- spec'):
            audit.link_file('A.lean', old + '\n' + old, old, {})

    def test_validity_links_are_checked_without_promoting_an_entire_rule(self):
        index = {'a.b': {}}
        text = '-- spec: a.b\ninductive Valid : Prop\n-- spec: a.b\ntheorem valid_iff : True'
        audit.link_file('A.lean', text, '', index)
        self.assertEqual(index['a.b'], {'judgments': ['A.lean#Valid'], 'theorems': ['A.lean#valid_iff']})
        with self.assertRaisesRegex(ValueError, 'unknown spec link'):
            audit.link_file('A.lean', text, '', {})

    def test_rule_changes_after_attributes_and_inside_fences(self):
        text = 'r[a.b]\nFirst\n#[cfg(x)]\n````\n# label\nr[example]\n```\n````\nLast\n## Next\n'
        self.assertEqual(list(audit.rules(text)), ['a.b'])
        self.assertTrue(audit.rules(text)['a.b'].endswith('Last'))
        p = self.put('spec/one.md', text.replace('Last', 'Changed'))
        with self.assertRaisesRegex(ValueError, 'a.b: record'):
            audit.check_boundary({p: text}, self.evidence)

    def test_validity_modules_require_citations_and_reachable_proofs(self):
        path = 'lean/Reference/Validity/Decision.lean'
        for body in ['theorem decided : True', 'inductive Permitted : Prop',
                     '-- plumbing: choice\ndef decide := false']:
            with self.assertRaisesRegex(ValueError, 'semantic rule link'):
                audit.link_file(path, body, body, {})
        old = '-- spec: rule.one\ntheorem decided : True'
        with self.assertRaisesRegex(ValueError, 'lost validity theorem links'):
            audit.validity_roots({}, {path: old})
        rows = {path: audit.link_file(path, old, '', {'rule.one': {}})}
        root = self.put('lean/Reference/Validity.lean', 'import Reference.Validity.Another')
        with self.assertRaisesRegex(ValueError, 'missing from the proof audit'):
            audit.validity_roots(rows, {})
        self.put(root, 'import Reference.Validity.Decision')
        self.put('lean/lakefile.toml', '[[lean_lib]]\nname="ElabTests"')
        with self.assertRaisesRegex(ValueError, 'must build'):
            audit.validity_roots(rows, {})
        self.put('lean/lakefile.toml',
                 '[[lean_lib]]\nname="ElabTests"\nroots=["Reference.Validity"]')
        audit.validity_roots(rows, {'lean/Reference/Validity/Old.lean': old})

    def test_revisions_outside_markers_remain_visible_and_separate(self):
        self.put('design/TRUST.md', 'User assumption about rule.id.')
        self.put('spec/test.md', 'r[rule.id]\nFirst.\n## Revisions\n`rule.id` is amended.\n'
                 '## Empty\nr[next.id]\nNext.')
        index = {'rule.id': {}, 'next.id': {}}
        sections = audit.surrounding(index)
        self.assertEqual(set(sections), {'spec/test.md:3', 'design/TRUST.md:1'})
        self.assertEqual(set(index['rule.id']['surrounding']), set(sections))
        self.assertNotIn('surrounding', index['next.id'])
        self.assertEqual(audit.rules((self.root / 'spec/test.md').read_text())['rule.id'], 'First.')

    def referenced_example(self):
        design = ('- **Status:** accepted\n## Design\n'
                  'Keep the access rules of RFC 0008.\n## Rules\n| `a.b` | ok |')
        path = self.put('design/rfcs/0046-term.md', design)
        index = {'a.b': {}, 'a.c': {'english': 'Access.\nHere.'}, 'a.d': {}}
        authority = dict(rfc='0046', via='a.b', passage='Keep the access rules of RFC 0008.')
        entry = dict(source='0008', authority=authority, rules={'a.c': 'Access. Here.'})
        data = {key: dict(legacy=False, rfcs={'0008': 'proposed'}) for key in index}
        data['a.b']['rfcs'] = {'0046': 'accepted'}
        return path, design, index, entry, data

    def test_reference_counts_only_reviewed_rules(self):
        _, _, rows, entry, records = self.referenced_example()
        audit.attach_references(rows, [entry])
        rows['a.c']['parts'] = [{}]
        report = audit.attach_provenance(rows, records)
        self.assertIn('Required by reference: 1', report)
        self.assertEqual(audit.current_claim_counts(rows), (1, 2))
        self.assertEqual(rows['a.c']['provenance']['rfcs'], {'0008': 'proposed'})
        self.assertTrue(rows['a.c']['provenance']['pending'])
        self.assertEqual(rows['a.d']['provenance']['group'], 'proposal only')

    def test_reference_needs_accepted_governing_passage_and_direct_row(self):
        path, design, rows, entry, _ = self.referenced_example()
        for changed in [design.replace('accepted', 'draft'), design.replace('Keep', 'Remove'),
                        design.replace('a.b', 'a.x'), design.replace('0008.', '0008.\nKeep the access rules of RFC 0008.')]:
            self.put(path, changed)
            with self.assertRaisesRegex(ValueError, 'reference authority'):
                audit.attach_references(rows, [entry])

    def test_reference_tracks_original_text_and_status(self):
        _, _, rows, entry, records = self.referenced_example()
        with self.assertRaisesRegex(ValueError, 'changed referenced rule'):
            audit.attach_references(rows, [dict(entry, rules={'a.c': 'Access.'})])
        audit.attach_references(rows, [entry])
        for status in ['accepted', 'superseded', 'draft']:
            records['a.c']['rfcs']['0008'] = status
            with self.assertRaisesRegex(ValueError, 'reference basis'):
                audit.attach_provenance(rows, records)

    def test_reference_cannot_mask_a_retirement_or_count_twice(self):
        _, _, rows, entry, _ = self.referenced_example()
        for key in ['a.x', 'a.c']:
            rows['a.c']['retirement'] = {}
            with self.assertRaisesRegex(ValueError, 'retired reference'):
                audit.attach_references(rows, [dict(entry, rules={key: 'Access. Here.'})])
        del rows['a.c']['retirement']
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            audit.attach_references(rows, [entry, entry])

    def test_accepted_and_legacy_origins_survive_pending_changes(self):
        records = {
            'a.b': {'legacy': False, 'rfcs': {'0001': 'accepted', '0002': 'draft'}},
            'a.c': {'legacy': True, 'rfcs': {'0002': 'proposed'}},
            'a.d': {'legacy': False, 'rfcs': {'0002': 'proposed'}},
            'a.e': {'legacy': False, 'rfcs': {'0001': 'superseded'}},
        }
        index = {key: {} for key in records}
        audit.attach_provenance(index, records)
        self.assertEqual([row['provenance']['group'] for row in index.values()],
                         ['accepted RFC', 'legacy', 'proposal only', 'historical'])
        self.assertTrue(index['a.b']['provenance']['pending'])
        with self.assertRaisesRegex(ValueError, 'rule sets differ'):
            audit.attach_provenance(index, {})
        with self.assertRaisesRegex(ValueError, 'missing RFC'):
            audit.attach_provenance({'a.b': {}}, {'a.b': {'legacy': False, 'rfcs': {}}})

    def test_accepted_removal_overrides_prior_rfc_and_legacy(self):
        path = self.put('design/rfcs/0003-end.md', '- **Status:** accepted\n')
        chapter = self.put('spec/3-end.md', f'[RFC 0003](../{path})\n`a.b` and `a.c` are removed.')
        anchor = dict(rfc='0003', chapter=chapter, passage='`a.b` and `a.c` are removed.')
        entry = dict(rules={'a.b': ['0001'], 'a.c': []}, authority=anchor)
        rows = {'a.b': {}, 'a.c': {}, 'a.d': {}}
        audit.attach_retirements(rows, [entry])
        data = {'a.b': dict(legacy=False, rfcs={'0001': 'accepted', '0004': 'draft'}),
                'a.c': dict(legacy=True, rfcs={}), 'a.d': dict(legacy=True, rfcs={})}
        audit.attach_provenance(rows, data)
        self.assertEqual(audit.current_claim_counts(rows), (0, 1))
        self.assertTrue(rows['a.b']['provenance']['pending'])
        self.assertEqual(rows['a.c']['retirement']['authority'], anchor)
        data['a.b']['rfcs']['0004'] = 'accepted'
        with self.assertRaisesRegex(ValueError, 'accepted RFCs changed'):
            audit.attach_provenance(rows, data)
        with self.assertRaisesRegex(ValueError, 'changed retirement'):
            audit.attach_retirements({'a.d': {}}, [dict(entry, rules={'a.d': []})])
        self.put(path, '- **Status:** proposed\n')
        with self.assertRaisesRegex(ValueError, 'changed retirement'):
            audit.attach_retirements({'a.b': {}, 'a.c': {}}, [entry])

    def test_retirement_requires_unique_authority_and_no_active_claims(self):
        anchor = dict(rfc='0002', revision='Retired.')
        entry = dict(rules={'a.b': []}, authority=anchor)
        rows = {'a.b': dict(revisions=[anchor], unreviewedRevisions=[anchor])}
        audit.attach_retirements(rows, [entry])
        self.assertEqual(rows['a.b']['unreviewedRevisions'], [])
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            audit.attach_retirements(rows, [entry])
        for row in [{}, dict(revisions=[anchor, dict(rfc='0003', revision='Restored.')]),
                    dict(revisions=[anchor], parts=[{}]), dict(revisions=[anchor], stale=True)]:
            with self.assertRaises(ValueError):
                audit.attach_retirements({'a.b': row}, [entry])

    def test_scope_needs_a_real_theorem_and_exposes_the_unmapped_remainder(self):
        path = audit.VALIDITY + 'Demo.lean'
        rows = {path: [{'kind': 'theorem', 'name': 'go', 'rules': ['a.b']}]}
        part = dict(quote='B is legal.', proofs=['Demo.go'], scope='B at top level.')
        records = {'a.b': dict(parts=[part], open='Nested cases.')}
        index = {'a.b': {'english': 'A. B is\nlegal. C.'}}
        audit.attach_clauses(index, rows, records, {})
        self.assertEqual(index['a.b']['unmapped'], ['A.', 'C.'])
        with self.assertRaisesRegex(ValueError, 'missing or ambiguous theorem'):
            audit.attach_clauses(index, {}, records, {})
        with self.assertRaisesRegex(ValueError, 'missing clause scope'):
            audit.attach_clauses(index, rows, {}, {})
        with self.assertRaisesRegex(ValueError, 'overlapping quotes'):
            audit.attach_clauses(index, rows, {'a.b': dict(parts=[part, part], open='C.')}, {})

    def test_accepted_amendment_has_its_own_english_anchor(self):
        path = 'design/rfcs/0007-heads.md'
        design = ('- **Status:** accepted\n\n## Motivation\nExample only.\n'
                  '## Design\nA model wraps its type.\n## Rules\n| `a.b` | example |\n')
        self.put(path, design)
        rows = {audit.VALIDITY + 'Head.lean': [dict(kind='theorem', name='form', rules=['a.b'])]}
        part = dict(quote='A model wraps its type.', rfc='0007', scope='The form check.', proofs=['Head.form'])
        rec = {'a.b': dict(parts=[part], open='Review the original rule and the other cases.')}
        index = {'a.b': dict(english='Original rule.')}
        audit.attach_clauses(index, rows, rec, {audit.CLAUSES: '{}'})
        self.assertEqual(index['a.b']['unmapped'], ['Original rule.'])
        for invalid in [design.replace('accepted', 'proposed'), design.replace('a.b', 'a.c'),
                        design.replace('A model wraps its type.', 'Another rule.')]:
            self.put(path, invalid)
            with self.assertRaisesRegex(ValueError, 'quote missing'):
                audit.attach_clauses(index, rows, rec, {audit.CLAUSES: '{}'})
        audit.attach_clauses(index, rows, rec, {})
        self.assertTrue(index['a.b']['stale'])

    def test_accepted_governing_passage_can_stale_a_complete_rule(self):
        rfc = self.put('design/rfcs/0012-amend.md', '- **Status:** accepted')
        chapter = self.put('spec/12-amend.md', '[RFC 0012](../design/rfcs/0012-amend.md)\n'
                           '`a.b` now takes a proof.')
        anchor = dict(rfc='0012', chapter=chapter, passage='`a.b` now takes a proof.')
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(scope='Call with evidence.', exhaustive='All calls.', proofs=['Demo.go'],
                    quote='Older wording.', authority=anchor)
        records = {'a.b': dict(parts=[part], complete='Amended call signature.')}
        index = {'a.b': dict(english='Older wording.')}
        audit.attach_clauses(index, rows, records, {})
        self.assertFalse(index['a.b'].get('stale'))
        self.put(rfc, '- **Status:** proposed')
        audit.attach_clauses(index, rows, records, {})
        self.assertTrue(index['a.b']['stale'])
        self.put(rfc, '- **Status:** accepted')
        self.put(chapter, '[RFC 0012](../design/rfcs/0012-amend.md)\nNew text.')
        with self.assertRaisesRegex(ValueError, 'governing passage changed'):
            audit.attach_clauses(index, rows, records, {audit.CLAUSES: '{}'})
        self.assertFalse(audit.current_authority(dict(anchor, rfc='0013')))
        with self.assertRaisesRegex(ValueError, 'invalid governing passage'):
            audit.current_authority(dict(anchor, chapter='../elsewhere.md'))

    def test_revision_table_layouts(self):
        self.put('design/rfcs/0001-example.md', """- **Status:** accepted
## Revised rules
| Rule | Revision |
|---|---|
| `a.b` | Write `forall |j: Nat| ..`. |
## Accepted rules that change
| Rule | From | Change |
|---|---|---|
| `a.c`, `a.b` | `x.y` | Revised `z.w`. |

| Rule | Change |
| --- | --- |
| Unmarked | Also changed. |

| Rule | Revision | Examples |
|:---|---|---:|
| `a.d` | Use `x\\|y`. | `z.w` |
""")
        self.assertEqual([(ids, anchor['revision']) for _, _, ids, anchor in audit.revision_rows()],
                         [(['a.b'], 'Write `forall |j: Nat| ..`.'),
                          (['a.c', 'a.b'], 'Revised `z.w`.'),
                          ([], 'Also changed.'), (['a.d'], 'Use `x\\|y`.')])

    def test_only_accepted_amendment_tables_confer_authority(self):
        self.put('design/rfcs/0001-open.md', '- **Status:** proposed\n'
                 '| Rule | Change |\n|---|---|\n| `a.b` | Pending. |')
        self.put('design/rfcs/0002-example.md', '- **Status:** accepted\n'
                 '| Rule | Examples |\n|---|---|\n| `a.b` | Sample. |\n'
                 '| Rule | What changed | Decision |\n|---|---|---|\n| `a.b` | Maybe. | Open. |')
        self.assertEqual(list(audit.revision_rows()), [])

    def test_replacement_table_tracks_every_predecessor_and_preserves_target(self):
        row = '| `a.b`, `a.c` | `x.y` and library implementations |'
        path = self.put('design/rfcs/0080-replace.md', '- **Status:** accepted\n'
                        '| Current rule | Becomes |\n|---|---|\n' + row)
        anchor = dict(rfc='0080', revision='`x.y` and library implementations')
        self.assertEqual(list(audit.revision_rows()), [(path + ':4', row, ['a.b', 'a.c'], anchor)])
        self.put(path, '- **Status:** proposed\n| Current rule | Becomes |\n|---|---|\n' + row)
        self.assertEqual(list(audit.revision_rows()), [])

    def test_new_amendment_invalidates_whole_review_with_unchanged_text(self):
        part = dict(quote='Old.', scope='Old.', exhaustive='Only clause.', proofs=['Demo.go'])
        records = {'a.b': dict(parts=[part], complete='Whole rule.')}
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        index = {'a.b': dict(english='Old.')}
        rfc = '- **Status:** accepted\n| Rule | Revision |\n|---|---|\n| `a.b` | New. |'
        self.put('design/rfcs/0009-update.md', rfc)
        audit.attach_clauses(index, rows, records, {})
        self.assertTrue(index['a.b'].get('stale'))
        self.assertEqual(index['a.b']['unreviewedRevisions'], [dict(rfc='0009', revision='New.')])
        with self.assertRaisesRegex(ValueError, 'review accepted amendments'):
            audit.attach_clauses(index, rows, records, {audit.CLAUSES: '{}'})
        partial = {'a.b': dict(parts=[part], open='Review the amendment.')}
        index = {'a.b': dict(english='Old.')}
        audit.attach_clauses(index, rows, partial, {})
        self.assertNotIn('stale', index['a.b'])
        self.assertEqual(index['a.b']['unreviewedRevisions'], index['a.b']['revisions'])

    def test_chapter_revision_uses_its_attributed_rfc_and_rule_column(self):
        path = self.put('design/rfcs/0003-update.md', '- **Status:** accepted\n')
        self.put('design/rfcs/0018-other.md', '- **Status:** proposed\n')
        body = '| `a.b`, `a.c` | Use `x.y` and `forall |i| p`. |'
        chapter = self.put('spec/18-update.md', f'# 18. Title (RFC 0003)\n\n'
                           f'**Every rule comes from\n[RFC 0003](../{path}).**\n\n'
                           '| Rule | Revision |\n|---|---|\n' + body + '\n| A declaration | Other. |')
        result = list(audit.revision_rows())
        self.assertEqual(len(result), 2)
        self.assertEqual(result[0], (chapter + ':8', body, ['a.b', 'a.c'],
                                    dict(rfc='0003', chapter=chapter, passage=body)))
        self.assertEqual(result[1][2], [])
        self.assertTrue(audit.current_authority(result[0][3]))
        self.put(path, '- **Status:** proposed\n')
        self.assertEqual(list(audit.revision_rows()), [])

    def test_chapter_change_on_acceptance_invalidates_existing_review(self):
        path = self.put('design/rfcs/0012-update.md', '- **Status:** accepted\n')
        row = '| `a.b` (chapter 3) | A  change. |'
        text = f'[RFC 0012](../{path}) gives these rules.\n\n' \
            '| Existing rule | Change on acceptance |\n|---|---|\n' + row
        chapter = self.put('spec/12-update.md', text)
        anchor = dict(rfc='0012', chapter=chapter, passage=row)
        part = dict(quote='Old.', scope='Current.', exhaustive='Every case.', proofs=['Demo.go'])
        records = {'a.b': dict(parts=[part], complete='Whole rule.')}
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}

        def read():
            index = {'a.b': dict(english='Old.')}
            audit.attach_clauses(index, rows, records, {})
            return index['a.b']

        self.assertTrue(read().get('stale'))
        part['authority'] = anchor
        self.assertFalse(read().get('stale'))
        self.assertEqual(read()['unreviewedRevisions'], [])
        self.put(chapter, text + '\n| `a.b` | A second change. |')
        self.assertTrue(read().get('stale'))
        self.put(chapter, text.replace('A  change.', 'Another change.'))
        self.assertTrue(read().get('stale'))
        self.put(chapter, text.replace('Change on acceptance', 'Example'))
        self.assertTrue(read().get('stale'))

    def test_incidental_rfc_links_and_fenced_tables_do_not_amend(self):
        table = '| Rule | Revision |\n|---|---|\n| `a.b` | Change. |\n'
        path = self.put('design/rfcs/0012-live.md', '- **Status:** accepted\n~~~\n' + table + '~~~\n')
        link = f'[RFC 0012](../{path})'
        self.put('spec/comment.md', f'# Other\n\nDetails.\n\nSee {link}.\n' + table)
        self.put('spec/wrong.md', f'# Title (RFC 0007)\n\n{link}\n' + table)
        self.put('spec/different.md', '[RFC 0012](../design/rfcs/0012-other.md)\n' + table)
        self.put('spec/sample.md', 'These rules are from ' + link + '.\n```\n' + table + '```\n')
        self.assertEqual(list(audit.revision_rows()), [])
        self.put('spec/multi.md', 'These rules are from ' + link + '.\n' + table)
        self.assertEqual([r[2] for r in audit.revision_rows()], [['a.b']])

    def test_removed_marker_requires_review_of_other_revisions(self):
        path = self.put('design/rfcs/0008-end.md', '- **Status:** accepted\n')
        row = '| `a.b` | Removed. |'
        chapter = self.put('spec/8-end.md', f'[RFC 0008](../{path})\n'
                           '| Rule | Revision |\n|---|---|\n' + row)
        anchor = dict(rfc='0008', chapter=chapter, passage=row)
        other = dict(rfc='0003', revision='Earlier.')
        entry = dict(rules={'a.b': []}, authority=anchor, otherRevisions={'a.b': [other]})
        index = {'a.b': dict(revisions=[other, anchor])}
        audit.attach_retirements(index, [entry])
        self.assertEqual(index['a.b']['unreviewedRevisions'], [])
        for revisions in [[anchor], [other], [other, anchor, other], [other, anchor, anchor],
                          [other, anchor, dict(rfc='0009', revision='Reintroduced.')]]:
            with self.assertRaisesRegex(ValueError, 'changed retirement'):
                audit.attach_retirements({'a.b': dict(revisions=revisions)}, [entry])

    def test_chapter_and_multiple_amendments_are_all_checked(self):
        text = '- **Status:** accepted\n| Rule | Change |\n|---|---|\n| `a.b` | Revision. |'
        path = self.put('design/rfcs/0008-first.md', text)
        other = self.put('design/rfcs/0009-next.md', text)
        chapter = self.put('spec/first.md', '[RFC 0008](../design/rfcs/0008-first.md)\nCurrent.')
        anchors = [dict(rfc='0008', chapter=chapter, passage='Current.'),
                   dict(rfc='0008', revision='Revision.'), dict(rfc='0009', revision='Revision.')]
        part = dict(quote='Old.', scope='Updated.', exhaustive='All.', proofs=['Demo.go'], authority=anchors)
        records = {'a.b': dict(parts=[part], complete='Both reviewed.')}
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}

        def read():
            index = {'a.b': dict(english='Old.')}
            audit.attach_clauses(index, rows, records, {})
            return index['a.b']

        self.assertNotIn('stale', read())
        self.assertEqual(read()['unreviewedRevisions'], [])
        self.put(other, text.replace('Revision.', 'Changed.'))
        self.assertTrue(read().get('stale'))
        self.put(other, text)
        self.put(path, text.replace('accepted', 'proposed'))
        self.assertTrue(read().get('stale'))
        self.put(path, text)
        self.put(chapter, 'No longer current.')
        self.assertTrue(read().get('stale'))
        part['authority'] = []
        with self.assertRaisesRegex(ValueError, 'empty authority'):
            read()

    def test_accepted_amendments_only_attach_to_the_rule_column(self):
        text = ('- **Status:** accepted\n## Rules revised when built\n'
                '| Rule | Revision |\n|---|---|\n'
                '| `a.b` (RFC 0010), `a.c` | Applies also to unions (see `x.y`). |\n'
                '| `X.acquire()` | Retire this row. |\n'
                '## Interactions\n| `x.y` | Other discussion. |\n')
        path = self.put('design/rfcs/0012-unions.md', text)
        self.put('design/TRUST.md', '')
        index = {k: dict(english='Old.') for k in ['a.b', 'a.c', 'x.y']}
        sections = audit.surrounding(index)
        self.assertEqual(len(sections), 2)  # Include the row without a marked ID.
        self.assertEqual(sections[path + ':5']['mentions'], ['a.b', 'a.c'])
        self.assertNotIn('surrounding', index['x.y'])
        anchor = dict(rfc='0012', revision='Applies also to unions (see `x.y`).')
        part = dict(quote='Old.', scope='Updated.', authority=anchor, proofs=['Demo.go'])
        records = {'a.b': dict(parts=[part], open='Other cases.')}
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        audit.attach_clauses(index, rows, records, {})
        self.assertEqual(index['a.b']['revisions'], [anchor])
        self.assertNotIn('stale', index['a.b'])
        for before, after in [('accepted', 'proposed'), ('unions', 'enums'), ('`a.b`', '`x.y`')]:
            self.put(path, text.replace(before, after))
            changed = {'a.b': dict(english='Old.')}
            audit.attach_clauses(changed, rows, records, {})
            self.assertTrue(changed['a.b']['stale'])

    def test_semantic_witness_map_covers_the_decided_programs_for_the_rule(self):
        path = self.put('litmus/demo/yes.accept.prvb', '//~ spec: x.other, a.b')
        self.put('litmus/demo/open.open.prvb', '//~ spec: a.b')
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(quote='A.', scope='A.', proofs=['Demo.go'])
        rec = dict(parts=[part], open='Further clauses.', witnesses={path: 'Demo.go'})
        index = {'a.b': dict(english='A.')}
        audit.attach_clauses(index, rows, {'a.b': rec}, {})
        self.assertEqual(index['a.b']['witnesses'], {path: 'Demo.go'})
        with self.assertRaisesRegex(ValueError, 'uncited witness theorem'):
            audit.attach_clauses(index, rows, {'a.b': dict(rec, witnesses={path: 'Demo.else'})}, {})
        self.put('litmus/demo/no.reject.prvb', '//~ spec: a.b')
        with self.assertRaisesRegex(ValueError, 'differ from attributed litmus'):
            audit.attach_clauses(index, rows, {'a.b': rec}, {})

    def test_opposite_examples_block_completion_for_both_attributions(self):
        yes = self.put('litmus/a.accept.prvb', '//~ spec: a.b\n\nfn f() { _ }\n')
        no = self.put('litmus/b.reject.prvb', '//~ spec: b.c\nfn f() { _ } //~ error[P0312]: fact')
        index = {key: dict(english='A.') for key in ['a.b', 'b.c', 'c.d']}
        audit.attach_clauses(index, {}, {}, {})
        self.assertNotIn('conflictingExamples', index['c.d'])
        for key in ('a.b', 'b.c'):
            self.assertEqual(index[key]['conflictingExamples'], [(yes, no)])
            with self.assertRaisesRegex(ValueError, 'opposite verdicts'):
                audit.attach_clauses(index, {}, {key: dict(complete='Reviewed.')}, {})
        self.put(no, '//~ spec: b.c\nfn f() { missing } //~ error[P0100]: nothing named')
        audit.attach_clauses(index, {}, {}, {})
        self.assertFalse(any('conflictingExamples' in row for row in index.values()))

    def test_quoted_annotation_marker_preserves_program_text(self):
        self.put('litmus/yes.accept.prvb', '//~ spec: a.b\nfn f() { "//~ one" }')
        self.put('litmus/no.reject.prvb', '//~ spec: a.b\nfn f() { "//~ two" }')
        self.assertEqual(list(audit.single_file_conflicts()), [])

    def test_same_outcomes_and_open_examples_do_not_conflict(self):
        for name in ('a.accept', 'b.accept', 'c.open'):
            self.put(f'litmus/{name}.prvb', '//~ spec: a.b\nfn f() {}')
        self.assertEqual(list(audit.single_file_conflicts()), [])

    def test_decided_examples_require_reviewed_sources_and_current_record(self):
        yes = self.put('litmus/demo/yes.accept.prvb', '//~ spec: a.b')
        no = 'litmus/demo/no.reject.prvb'
        new = '//~ spec: a.b\nfn explicit() {}'
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(quote='Same.', scope='Both variants.', proofs=['Demo.go'], exhaustive='All inputs.')
        extra = dict(decision='both-cases', part=0, witnesses={no: 'Demo.go'},
                     sha256={no: hashlib.sha256(new.encode()).hexdigest()})
        rec = dict(parts=[part], complete='Reviewed.', witnesses={yes: 'Demo.go'}, companion=extra)

        def check():
            row = dict(english='Same.')
            audit.attach_clauses({'a.b': row}, rows, {'a.b': rec}, {audit.CLAUSES: '{}'})
            return row['witnesses']

        self.put(no, '//~ spec: a.c\nfn inferred() {}')
        self.assertEqual(check(), {yes: 'Demo.go'})
        self.put(no, new)
        with self.assertRaisesRegex(ValueError, 'differ from attributed'):
            check()
        path = 'design/decisions/both-cases.md'
        text = (f'# Both\n- **Rules or area:** `a.b`\n- **Source:** owner\n'
                f'- **Recorded in:** [explicit](../../{no})\n')
        for stale in (text.replace('Both', 'PROVISIONAL (agent): Both'),
                      text + '- **Superseded by:** later.md\n', text.replace('a.b', 'a.bc')):
            self.put(path, stale)
            with self.assertRaisesRegex(ValueError, 'must be current'):
                check()
        self.put(path, text.replace(no, yes))
        with self.assertRaisesRegex(ValueError, 'reviewed example'):
            check()
        self.put(path, text)
        self.assertEqual(check(), {yes: 'Demo.go', no: 'Demo.go'})
        self.assertEqual(rec['witnesses'], {yes: 'Demo.go'})
        self.put(no, new.replace('explicit', 'inferred'))
        with self.assertRaisesRegex(ValueError, 'reviewed example'):
            check()
        extra['witnesses'][no] = 'Demo.unrelated'
        with self.assertRaisesRegex(ValueError, 'must cite this clause'):
            check()

    def test_replacement_only_closes_on_corrected_decided_examples(self):
        yes = self.put('litmus/demo/yes.accept.prvb', '//~ spec: a.b')
        old = '//~ spec: a.b\nfn inferred() {}'
        new = '//~ spec: a.b\nfn explicit() {}'
        no = self.put('litmus/demo/no.reject.prvb', old)
        path = 'design/decisions/changed-sample.md'
        decision = (f'# Correct example\n- **Rules or area:** `a.b`\n- **Source:** owner\n'
                    f'- **Recorded in:** [test](../../{no})\n')
        rows = {audit.VALIDITY + 'Example.lean': [dict(kind='theorem', name='test', rules=['a.b'])]}
        part = dict(quote='Rule.', scope='All cases.', proofs=['Example.test'], exhaustive='Every case.')
        companion = dict(decision='changed-sample', part=0, witnesses={no: 'Example.test'},
                         replaces={no: hashlib.sha256(old.encode()).hexdigest()},
                         sha256={no: hashlib.sha256(new.encode()).hexdigest()}, complete='Both reviewed.')
        rec = dict(parts=[part], open='Old example contradicts rule.',
                   witnesses={yes: 'Example.test'}, companion=companion)

        def check():
            row = dict(english='Rule.')
            audit.attach_clauses({'a.b': row}, rows, {'a.b': rec}, {audit.CLAUSES: '{}'})
            return row

        base = check()
        self.assertNotIn('complete', base)
        self.assertNotIn(no, base['witnesses'])
        self.assertEqual(base['disputedExamples'], [no])
        self.put(no, new)
        with self.assertRaisesRegex(ValueError, 'changed without its decision'):
            check()
        self.put(path, decision)
        self.put(no, old)
        with self.assertRaisesRegex(ValueError, 'reviewed example'):
            check()
        self.put(no, new)
        current = check()
        self.assertIn('complete', current)
        self.assertNotIn('disputedExamples', current)
        self.assertEqual(current['witnesses'][no], 'Example.test')
        self.assertIn('open', rec)
        companion['replaces'] = dict(companion['sha256'])
        with self.assertRaisesRegex(ValueError, 'invalid replacement'):
            check()

    def test_companion_review_moves_text_and_witnesses_together(self):
        yes = self.put('litmus/demo/yes.accept.prvb', '//~ spec: a.b')
        no = 'litmus-packages/demo/no.reject.json'
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(quote='Old.', scope='Both variants.', proofs=['Demo.go'], exhaustive='All inputs.')
        extra = dict(rfc='0012', part=0, quote='New.', witnesses={no: 'Demo.go'})
        rec = dict(parts=[part], complete='Reviewed.', witnesses={yes: 'Demo.go'}, companion=extra)

        def check(text):
            row = dict(english=text)
            audit.attach_clauses({'a.b': row}, rows, {'a.b': rec}, {audit.CLAUSES: '{}'})
            return row['witnesses']

        self.assertEqual(check('Old.'), {yes: 'Demo.go'})
        with self.assertRaisesRegex(ValueError, 'quote missing'):
            check('New.')
        path = 'design/rfcs/0012-demo.md'
        body = '- **Status:** accepted\n## Design\nNew.\n## Rules\n| `a.b` | Example |\n'
        for invalid in [body.replace('accepted', 'proposed'), body.replace('a.b', 'a.c')]:
            self.put(path, invalid)
            with self.assertRaisesRegex(ValueError, 'must be accepted'):
                check('Old.')
        self.put(path, body)
        with self.assertRaisesRegex(ValueError, 'differ from attributed'):
            check('New.')
        self.put(no, json.dumps(dict(spec=['a.b'])))
        with self.assertRaisesRegex(ValueError, 'quote missing'):
            check('Old.')
        self.assertEqual(check('New.'), {yes: 'Demo.go', no: 'Demo.go'})
        self.assertEqual(part['quote'], 'Old.')
        self.assertEqual(rec['witnesses'], {yes: 'Demo.go'})
        with self.assertRaisesRegex(ValueError, 'cite this clause'):
            audit.active_review('a.b', dict(rec, companion=dict(extra, witnesses={no: 'Demo.other'})))

    def test_package_verdict_change_requires_both_exact_revisions(self):
        base = self.put('litmus/demo/start.accept.prvb', '//~ spec: a.b')
        old = 'litmus-packages/demo/old.reject.json'
        yes = 'litmus-packages/demo/new.accept.json'
        no = 'litmus-packages/demo/borrow.reject.json'
        sources = {p: json.dumps(dict(spec=['a.b'], question=p)) for p in [old, yes, no]}
        digests = {p: hashlib.sha256(s.encode()).hexdigest() for p, s in sources.items()}
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(quote='Old.', scope='All.', exhaustive='All inputs.', proofs=['Demo.go'])
        other = dict(rfc='0012', part=0, quote='New.', complete='Accepted.',
                     replaces={old: digests[old]}, sha256={p: digests[p] for p in [yes, no]},
                     witnesses={yes: 'Demo.go', no: 'Demo.go'})
        rec = dict(parts=[part], open='Pending.', witnesses={base: 'Demo.go'}, companion=other)

        def check(text):
            row = dict(english=text)
            audit.attach_clauses({'a.b': row}, rows, {'a.b': rec}, {audit.CLAUSES: '{}'})
            return row

        self.put(old, sources[old])
        before = check('Old.')
        self.assertEqual(before['disputedExamples'], [old])
        self.assertNotIn('complete', before)
        self.assertNotIn(old, before['witnesses'])
        self.put(old, sources[old] + ' ')
        with self.assertRaisesRegex(ValueError, 'reviewed package'):
            check('Old.')
        self.put(old, sources[old])
        self.put(yes, sources[yes])
        with self.assertRaisesRegex(ValueError, 'other revision'):
            check('Old.')
        self.put('design/rfcs/0012-demo.md',
                 '- **Status:** accepted\n## Design\nNew.\n## Rules\n| `a.b` | Both |\n')
        with self.assertRaisesRegex(ValueError, 'other revision'):
            check('New.')
        (self.root / old).unlink()
        with self.assertRaisesRegex(ValueError, 'reviewed package'):
            check('New.')
        self.put(no, sources[yes])
        with self.assertRaisesRegex(ValueError, 'reviewed package'):
            check('New.')
        self.put(no, sources[no])
        after = check('New.')
        self.assertEqual(set(after['witnesses']), {base, yes, no})
        self.assertIn('complete', after)
        self.assertNotIn('disputedExamples', after)
        other['sha256'].pop(no)
        with self.assertRaisesRegex(ValueError, 'invalid package replacement'):
            check('New.')

    def test_only_a_complete_accepted_revision_closes_an_open_clause(self):
        yes = self.put('litmus/demo/yes.accept.prvb', '//~ spec: a.b')
        no = 'litmus/demo/no.reject.prvb'
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(quote='Old.', scope='Both.', exhaustive='All inputs.', proofs=['Demo.go'])
        other = dict(rfc='0012', part=0, quote='New.', witnesses={no: 'Demo.go'}, complete='Settled.')
        rec = dict(parts=[part], open='Pending.', witnesses={yes: 'Demo.go'}, companion=other)

        def check(text):
            row = dict(english=text)
            audit.attach_clauses({'a.b': row}, rows, {'a.b': rec}, {audit.CLAUSES: '{}'})
            return row

        self.assertNotIn('complete', check('Old.'))
        path = 'design/rfcs/0012-demo.md'
        body = '- **Status:** accepted\n## Design\nNew.\n## Rules\n| `a.b` | Both |\n'
        self.put(path, body.replace('accepted', 'proposed'))
        with self.assertRaisesRegex(ValueError, 'must be accepted'):
            check('New.')
        self.put(path, body)
        with self.assertRaisesRegex(ValueError, 'differ from attributed'):
            check('New.')
        self.put(no, '//~ spec: a.b')
        with self.assertRaisesRegex(ValueError, 'whole-rule'):
            check('New. Another premise.')
        self.assertEqual(check('New.')['complete'], 'Settled.')
        self.assertIn('open', rec)
        other['complete'] = ''
        with self.assertRaisesRegex(ValueError, 'invalid companion'):
            check('New.')

    def test_resolution_rejections_never_count_as_semantic_witnesses(self):
        yes = self.put('litmus/demo/yes.accept.prvb', '//~ spec: a.b')
        error = 'error[P0112]: unknown member'
        src = '//~ spec: a.b\nfn f() {} //~ ' + error + '\n'
        no = self.put('litmus/demo/no.reject.prvb', src)
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        part = dict(quote='A.', scope='A.', proofs=['Demo.go'])
        rec = dict(parts=[part], open='Further clauses.', witnesses={yes: 'Demo.go'},
                   resolutionRejections={no: error})
        index = {'a.b': dict(english='A.')}
        audit.attach_clauses(index, rows, {'a.b': rec}, {})
        self.assertEqual(index['a.b']['witnesses'], {yes: 'Demo.go'})
        self.assertEqual(index['a.b']['resolutionRejections'], {no: error})
        for invalid in [dict(rec, witnesses={yes: 'Demo.go', no: 'Demo.go'}),
                        dict(rec, witnesses={no: 'Demo.go'}, resolutionRejections={yes: error}),
                        {k: v for k, v in rec.items() if k != 'witnesses'}]:
            with self.assertRaises(ValueError):
                audit.attach_clauses(index, rows, {'a.b': invalid}, {})
        for fixture, expected in [(src.replace('member', 'method'), error),
                                  (src + '//~ error[P0206]: missing bound', error),
                                  (src.replace('P0112', 'P0206'), error.replace('P0112', 'P0206'))]:
            self.put(no, fixture)
            with self.assertRaisesRegex(ValueError, 'review earlier resolution rejection'):
                audit.attach_clauses(index, rows, {'a.b': dict(rec, resolutionRejections={no: expected})}, {})

    def test_package_witnesses_include_decided_examples_even_before_parser_support(self):
        cases = {'a.b': {'witnesses': {}}}
        yes = self.put('litmus-packages/demo/one.accept.json', '{"spec": ["x.other", "a.b"]}')
        no = self.put('litmus-packages/demo/two.reject.json', '{"spec": ["a.b"], "unparsed": {}}')
        self.put('litmus-packages/demo/three.open.json', '{"spec": ["a.b"]}')
        self.put('litmus-packages/demo/four.accept.json', '{"spec": ["x.other"]}')
        self.assertEqual(audit.semantic_witnesses(cases), {'a.b': {yes, no}})
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a.b'])]}
        rec = dict(parts=[dict(quote='A.', scope='A.', proofs=['Demo.go'])],
                   open='Further clauses.', witnesses={yes: 'Demo.go'})
        index = {'a.b': dict(english='A.')}
        with self.assertRaisesRegex(ValueError, 'differ from attributed litmus'):
            audit.attach_clauses(index, rows, {'a.b': rec}, {})
        rec['witnesses'][no] = 'Demo.go'
        audit.attach_clauses(index, rows, {'a.b': rec}, {})
        self.assertEqual(index['a.b']['witnesses'], rec['witnesses'])

    def test_replaced_claim_is_audited_separately(self):
        path = audit.VALIDITY + 'Demo.lean'
        rows = {path: [{'kind': 'theorem', 'name': 'go', 'rules': ['a.b']}]}
        part = dict(quote='A.', scope='Prior behavior.', proofs=['Demo.go'], revisedBy='a.c')
        records = {'a.b': dict(parts=[part], open='Review callers.')}
        index = {'a.b': {'english': 'A.'}, 'a.c': {'english': 'B.'}}
        audit.attach_clauses(index, rows, records, {})
        self.assertEqual(index['a.b']['parts'], [])
        self.assertEqual(index['a.b']['prior'], [part])
        with self.assertRaisesRegex(ValueError, 'invalid replacement'):
            audit.attach_clauses({'a.b': {'english': 'A.'}}, rows, records, {})

    def test_stale_quotes_do_not_silently_count_toward_current_evidence(self):
        path = audit.VALIDITY + 'Demo.lean'
        rows = {path: [{'kind': 'theorem', 'name': 'go', 'rules': ['a.b']}]}
        part = dict(quote='A.', scope='Only A.', proofs=['Demo.go'])
        records = {'a.b': dict(parts=[part], open='Other inputs.')}
        for body in ('A. B. A.', 'B. C.'):
            index = {'a.b': {'english': body}}
            audit.attach_clauses(index, rows, records, {})
            self.assertTrue(index['a.b']['stale'])
            self.assertEqual(index['a.b']['unmapped'], [body])
            with self.assertRaisesRegex(ValueError, 'quote missing or ambiguous'):
                audit.attach_clauses(index, rows, records, {audit.CLAUSES: ''})

    def test_whole_clause_review_cannot_hide_unmapped_text(self):
        part = dict(quote='A.', scope='Every input.', proofs=['Demo.go'])
        records = {'a': dict(parts=[part], complete='The stated decision is exhaustive.')}
        rows = {audit.VALIDITY + 'Demo.lean': [dict(kind='theorem', name='go', rules=['a'])]}
        with self.assertRaisesRegex(ValueError, 'coverage of all text'):
            audit.attach_clauses({'a': dict(english='A.')}, rows, records, {})
        part['exhaustive'] = 'Both results on every input are covered.'
        audit.attach_clauses({'a': dict(english='A.')}, rows, records, {})
        with self.assertRaisesRegex(ValueError, 'coverage of all text'):
            audit.attach_clauses({'a': dict(english='A. B.')}, rows, records, {})

    def test_joint_evidence_needs_current_claims_on_each_participant(self):
        item = dict(proof='Demo.both', rules=['a', 'b'], scope='On a shared input.')
        families = {'decision': dict(rules=['a', 'b', 'c'], open='Construct the input.', evidence=[item])}
        part = dict(proofs=['Demo.both'])
        index = {'a': dict(parts=[part]), 'b': dict(parts=[part]), 'c': {}}
        audit.attach_interactions(index, families)
        self.assertEqual(index['a']['clauseCoverage'], 'partial')
        self.assertEqual(index['a']['jointCoverage'], 'scoped')
        self.assertEqual(index['c']['jointCoverage'], 'pending')
        index['b']['stale'] = True
        audit.attach_interactions(index, families)
        self.assertEqual(index['a']['jointCoverage'], 'pending')
        index['b'] = dict(parts=[dict(proofs=['Demo.other'])])
        with self.assertRaisesRegex(ValueError, 'lacks current clause'):
            audit.attach_interactions(index, families)
        with self.assertRaisesRegex(ValueError, 'identify the decisions'):
            audit.attach_interactions(index, {})

    def test_conflict_overrides_other_scoped_proofs_only_on_current_participants(self):
        index = {key: dict(parts=[dict(proofs=['Demo.shared', 'Demo.no_model'])]) for key in 'abc'}
        evidence = [dict(proof='Demo.shared', rules=['a', 'c'], scope='A shared case.'),
                    dict(proof='Demo.no_model', rules=['a', 'b'], scope='No common decision.',
                         result='conflict')]
        families = {'decision': dict(rules=list(index), open='Reconcile a and b.', evidence=evidence)}
        audit.attach_interactions(index, families)
        self.assertEqual([row['jointCoverage'] for row in index.values()], ['conflict', 'conflict', 'scoped'])
        self.assertEqual(index['a']['clauseCoverage'], 'partial')
        self.assertEqual(len(index['a']['interactions']['decision']['evidence']), 2)
        index['b']['stale'] = True
        audit.attach_interactions(index, families)
        self.assertEqual([row['jointCoverage'] for row in index.values()], ['scoped', 'pending', 'scoped'])
        evidence[1]['result'] = 'typo'
        with self.assertRaisesRegex(ValueError, 'unknown interaction result'):
            audit.attach_interactions(index, families)

    def test_orphan_step_and_missing_litmus(self):
        self.put('spec/basic.md', 'r[a.b]\nA.')
        self.put('lean/RULES.tsv', '')
        self.put('lean/SourceRunMain.lean', '')
        evidence = {'steps': {'call': ['a.b']}, 'litmus': {'gone.accept.prvb': 'u32'}}
        self.put(audit.MANIFEST, json.dumps(evidence))
        with self.assertRaisesRegex(ValueError, 'no Lean declaration'):
            audit.inventory({})
        self.put('lean/Reference/Source.lean', '-- spec: a.b\ndef f := 0')
        with self.assertRaisesRegex(ValueError, 'missing gone'):
            audit.inventory({})

    def test_gap_limits_by_family_code_and_whole_program(self):
        gaps = {'types': ['P0223'], 'regions': {'reason': 1}}
        row = {'case': 'one', 'regions': [['pkg', 'file', 1, 2, 'reason']], 'unsupported': []}
        data = {'uses': 3, 'codes': 4, 'missing': ['P0223'], 'errors': 1,
                'disagreements': 0, 'cases': [row]}
        self.assertIn('1 regions skipped', audit.stage_check('types', data, gaps))
        for mutant in [dict(row, regions=row['regions'] * 2),
                       dict(row, regions=[['pkg', 'file', 1, 2, 'another reason']]),
                       dict(row, unsupported=['unknown declaration'])]:
            with self.assertRaises(ValueError):
                audit.stage_check('types', dict(data, cases=[mutant]), gaps)
        for mutant in [dict(data, missing=['P0211']), dict(data, cases=[]),
                       dict(data, cases=[row, row]), dict(data, uses=0)]:
            with self.assertRaises(ValueError):
                audit.stage_check('types', mutant, gaps)


if __name__ == '__main__':
    unittest.main()
