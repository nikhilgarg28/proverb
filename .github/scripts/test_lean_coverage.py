import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
import lean_coverage as audit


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
            return audit.links(text, {'decide'}, {'a.b'}, 'A.lean')

        with self.assertRaisesRegex(ValueError, 'add -- spec'):
            check(body)
        with self.assertRaisesRegex(ValueError, 'unknown spec'):
            check('-- spec: a.c\n' + body)
        self.assertEqual(check('-- spec: a.b\n' + body)['a.b'], ['A.lean#decide'])
        self.assertFalse(check('-- plumbing: encode a result\n' + body))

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
