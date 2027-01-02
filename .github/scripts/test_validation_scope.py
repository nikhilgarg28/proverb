import copy
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest
import sys
sys.dont_write_bytecode = True

spec = importlib.util.spec_from_file_location('scope', Path(__file__).with_name('validation_scope.py'))
scope = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scope)


policy_spec = importlib.util.spec_from_file_location('policy', Path(__file__).with_name('compile_time_policy.py'))
policy = importlib.util.module_from_spec(policy_spec)
policy_spec.loader.exec_module(policy)


class ValidationScope(unittest.TestCase):
    def test_restack_approval_requires_the_current_matching_pr_label(self):
        pr = {'state': 'open', 'base': {'ref': 'main'},
              'head': {'ref': 'topic', 'sha': 'abc', 'repo': {'full_name': 'owner/repo'}},
              'labels': [{'name': 'compile-time-change'}]}
        self.assertTrue(policy.approved([pr], 'owner/repo', 'topic', 'abc'))
        self.assertFalse(policy.approved([], 'owner/repo', 'topic', 'abc'))
        for path, value in [(('state',), 'closed'), (('base', 'ref'), 'other'),
                            (('head', 'repo', 'full_name'), 'fork/repo'),
                            (('head', 'ref'), 'other'), (('head', 'sha'), 'old'),
                            (('labels',), []), (('labels',), [{'name': 'unrelated'}])]:
            with self.subTest(path=path, value=value):
                changed = copy.deepcopy(pr)
                item = changed
                for part in path[:-1]:
                    item = item[part]
                item[path[-1]] = value
                self.assertFalse(policy.approved([changed], 'owner/repo', 'topic', 'abc'))

    def test_implementation_changes_never_use_the_base_corpus(self):
        for path in ['compiler/crates/types/src/check.rs', 'compiler/xtask/src/reference.rs',
                     'lean/Reference/Check.lean', 'std/prim.template', 'litmus-core/new.accept.json',
                     'unknown-build-input']:
            with self.subTest(path=path):
                self.assertFalse(scope.design_only(['spec/02-types.md', path]))
        self.assertFalse(scope.design_only(['README.md']))
        self.assertFalse(scope.design_only([]))
        self.assertTrue(scope.design_only(['spec/02-types.md', 'litmus/new.accept.prvb', '.github/workflows/ci.yml']))

    def test_only_design_ranges_that_leave_ci_alone_skip_the_implementation_jobs(self):
        self.assertTrue(scope.skip_implementation(['spec/02-types.md', 'litmus/new.accept.prvb', 'issues/x.md']))
        self.assertTrue(scope.skip_implementation(['spec/02-types.md', 'changelog/2027-01-01-change.md']))
        self.assertFalse(scope.skip_implementation(['changelog/2027-01-01-change.md']))
        # a spike beside the design it informs, but not one alone
        self.assertTrue(scope.skip_implementation(['design/rfcs/x.md', 'spikes/x/Try.lean']))
        self.assertFalse(scope.design_only(['spikes/x/Try.lean']))
        self.assertFalse(scope.skip_implementation(['spec/02-types.md', '.github/workflows/ci.yml']))
        self.assertFalse(scope.skip_implementation(['spec/02-types.md', 'compiler/crates/types/src/check.rs']))
        self.assertFalse(scope.skip_implementation(['README.md']))
        self.assertFalse(scope.skip_implementation([]))

    def test_rule_tables_are_repository_metadata(self):
        self.assertTrue(scope.skip_implementation([
            'spec/02-types.md', 'lean/Reference/rule-status.tsv', 'lean/Reference/rule-revisions.tsv',
            'lean/Reference/rule-unbuilt.tsv']))
        self.assertFalse(scope.design_only([
            'spec/02-types.md', 'lean/Reference/rule-status.tsv', 'lean/Reference/Check.lean']))

    def test_chapter13_guard_requires_a_current_record_for_each_removed_program(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            corpus = root / 'litmus-chapter13'
            corpus.mkdir()
            for name in ('prelude.json', 'old.accept.json', 'old.accept.core',
                         'earlier.reject.json'):
                (corpus / name).write_text('{}\n')
            records = root / 'litmus-chapter13-removals'
            records.mkdir()
            (records / 'earlier.reject.md').write_text('An earlier removal.\n')

            def git(*args):
                return subprocess.check_output(['git', '-C', temp, *args], text=True,
                                               stderr=subprocess.DEVNULL).strip()

            def commit(message):
                git('add', '-A')
                git('commit', '-m', message)

            def validate():
                return scope.prepare(root, base, 'HEAD', root / 'unused')

            git('init')
            git('config', 'user.name', 'Test')
            git('config', 'user.email', 'test@example.invalid')
            commit('base')
            base = git('rev-parse', 'HEAD')
            (corpus / 'new.accept.json').write_text('{}\n')
            (corpus / 'new.accept.core').write_text('{}\n')
            commit('extend the corpus')
            validate()

            (corpus / 'old.accept.json').unlink()
            (corpus / 'old.accept.core').unlink()
            commit('drop an old program while adding a new one')
            with self.assertRaisesRegex(SystemExit, r'old\.accept\.core\n  litmus-chapter13/old\.accept\.json'):
                validate()

            (records / 'old.accept.md').write_text('This program was replaced.\n')
            commit('record the replacement')
            validate()

            (corpus / 'earlier.reject.json').unlink()
            commit('a stale removal record does not apply')
            with self.assertRaisesRegex(SystemExit, r'earlier\.reject\.json'):
                validate()

            (records / 'earlier.reject.md').write_text('New reason to remove this program.\n')
            (corpus / 'prelude.json').unlink()
            (records / 'prelude.md').write_text('Attempt to remove the prelude.\n')
            commit('attempt to remove the shared prelude')
            with self.assertRaisesRegex(SystemExit, r'prelude\.json'):
                validate()

    def test_baseline_is_isolated_and_preserves_every_old_fixture(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve() / 'repo'; root.mkdir()
            def git(*args):
                return subprocess.check_output(['git', '-C', str(root), *args], text=True, stderr=subprocess.DEVNULL).strip()
            git('init'); git('config', 'user.name', 'Test'); git('config', 'user.email', 'test@example.invalid')
            for corpus in ('litmus', 'litmus-packages', 'diagnostics'):
                (root / corpus).mkdir()
                (root / corpus / 'old').write_text('base fixture\n')
                (root / corpus / 'deleted').write_text('deleted base fixture\n')
            git('add', '.'); git('commit', '-m', 'base'); base = git('rev-parse', 'HEAD')
            for corpus in ('litmus', 'litmus-packages', 'diagnostics'):
                (root / corpus / 'old').write_text('proposed change\n')
                (root / corpus / 'new').write_text('new semantic case\n')
                (root / corpus / 'deleted').unlink()
            (root / 'spec').mkdir(); (root / 'spec' / 'rule.md').write_text('new rule\n')
            git('add', '.'); git('commit', '-m', 'proposal')
            report = scope.prepare(root, base, 'HEAD', Path(temp) / 'validation')
            self.assertTrue(report['design_only'])
            selected = Path(report['root'])
            for corpus in ('litmus', 'litmus-packages', 'diagnostics'):
                with self.subTest(corpus=corpus):
                    self.assertEqual((selected / corpus / 'old').read_text(), 'base fixture\n')
                    self.assertEqual((selected / corpus / 'deleted').read_text(), 'deleted base fixture\n')
                    self.assertFalse((selected / corpus / 'new').exists())
                    self.assertTrue((root / corpus / 'new').exists())
                    self.assertFalse((root / corpus / 'deleted').exists())
                    self.assertEqual((root / corpus / 'old').read_text(), 'proposed change\n')
            self.assertTrue((selected / 'spec' / 'rule.md').exists())
            self.assertEqual(git('status', '--porcelain'), '')
            self.assertEqual(report['pending_semantic_fixtures'], sorted(
                f'{corpus}/{name}' for corpus in ('litmus', 'litmus-packages', 'diagnostics')
                for name in ('deleted', 'new', 'old')))
            (root / 'compiler').mkdir()
            (root / 'compiler' / 'implementation.rs').write_text('implementation change\n')
            git('add', '.'); git('commit', '-m', 'implementation')
            full = scope.prepare(root, base, 'HEAD', Path(temp) / 'unused')
            self.assertFalse(full['design_only'])
            self.assertEqual(Path(full['root']), root)
            self.assertEqual(full['pending_semantic_fixtures'], [])
            self.assertFalse((Path(temp) / 'unused').exists())



if __name__ == '__main__':
    unittest.main()
