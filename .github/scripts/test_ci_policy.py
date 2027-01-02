import contextlib
import io
from pathlib import Path
import unittest
from unittest.mock import patch

from ci_verdict import IMPLEMENTATION, REQUIRED, problems
from main_schedule import finished, main, previous_base
from pr_status import GATE, matching_pr, verdict


class MergeVerdict(unittest.TestCase):
    def setUp(self):
        self.results = {job: {'result': 'success'}
                        for job in (*REQUIRED, *IMPLEMENTATION, 'compile-time')}
        self.results['scope']['outputs'] = {'skip_implementation': 'false'}

    def test_required_jobs_cannot_skip_or_fail(self):
        self.assertEqual(list(problems(self.results, False)), [])
        for job in self.results:
            for result in ('skipped', 'failure', 'cancelled'):
                with self.subTest(job=job, result=result):
                    self.results[job]['result'] = result
                    self.assertIn(f'{job} returned {result}', problems(self.results, False))
                    self.results[job]['result'] = 'success'

    def test_only_known_scope_can_skip(self):
        for job in (*IMPLEMENTATION, 'compile-time'):
            self.results[job]['result'] = 'skipped'
        self.results['scope']['outputs']['skip_implementation'] = 'true'
        self.assertEqual(list(problems(self.results, False)), [])
        self.results['scope']['outputs'].clear()
        self.assertIn('scope did not publish a validation decision', problems(self.results, False))

    def test_label_only_excuses_the_compile_time_gate(self):
        self.results['compile-time']['result'] = 'skipped'
        self.assertEqual(list(problems(self.results, True)), [])
        self.results['model']['result'] = 'skipped'
        self.assertEqual(list(problems(self.results, True)), ['model returned skipped'])

    def test_schedule_requires_the_correct_workflow(self):
        run = dict(run_number=5, event='schedule', status='completed', conclusion='failure',
                   path='.github/workflows/ci.yml')
        self.assertTrue(finished(run, 6, 'ci.yml'))
        self.assertFalse(finished(run, 6, 'website.yml'))


class MainHistory(unittest.TestCase):
    def test_caller_and_reusable_workflow_allow_the_check_runs_read(self):
        workflows = Path(__file__).resolve().parents[1] / 'workflows'
        reusable = (workflows / 'main-schedule.yml').read_text()
        permissions = reusable.split('\npermissions:\n', 1)[1].split('\n\n', 1)[0]
        self.assertIn('  checks: read', permissions.splitlines())
        for name in ('ci.yml', 'lean-full.yml', 'runtime.yml', 'website.yml'):
            with self.subTest(workflow=name):
                caller = (workflows / name).read_text()
                due = caller.split('\n  due:\n', 1)[1].split('\n\n', 1)[0]
                self.assertIn('      checks: read', due.splitlines())

    def test_a_completed_push_with_work_is_a_base(self):
        def make(n, event, conclusion):
            return dict(id=n, run_number=n, event=event, conclusion=conclusion,
                        status='completed', path='.github/workflows/ci.yml', head_sha=str(n))

        runs = [make(9, 'schedule', 'failure'), make(8, 'schedule', 'success'),
                make(7, 'workflow_dispatch', 'success'), make(6, 'push', 'failure')]
        jobs = {
            9: [{'name': 'due / due', 'conclusion': 'failure'}],
            8: [{'name': 'main / repository', 'conclusion': 'skipped'}],
            6: [{'name': 'repository', 'conclusion': 'failure'}],
        }
        self.assertEqual(previous_base(runs, lambda run: jobs[run['id']],
                                       {'main / repository', 'repository'}, 10, 'ci.yml'), '6')

    def test_first_run_uses_the_parent_of_the_checked_out_commit(self):
        environment = dict(GITHUB_REPOSITORY='owner/repo', WORKFLOW='ci.yml',
                           WORK_JOB='main / repository', LEGACY_JOB='repository',
                           GITHUB_SHA='abc', GITHUB_RUN_NUMBER='10')
        reply = {'total_count': 0, 'check_runs': [], 'workflow_runs': []}
        with (patch.dict('os.environ', environment), patch('main_schedule.api', return_value=reply),
              patch('subprocess.check_output', return_value='parent\n') as git,
              contextlib.redirect_stdout(io.StringIO()) as out):
            main()
        git.assert_called_once_with(['git', 'rev-parse', 'abc^'], text=True)
        self.assertEqual(out.getvalue().splitlines(), ['run=true', 'base=parent'])


class CommitStatus(unittest.TestCase):
    def test_only_a_real_pr_gate_can_publish_success(self):
        run = {'conclusion': 'success'}
        self.assertEqual(verdict(run, [{'name': GATE, 'conclusion': 'success'}]), 'success')
        self.assertEqual(verdict(run, [{'name': GATE, 'conclusion': 'skipped'}]), 'failure')
        self.assertEqual(verdict(run, [{'name': 'manual / scope', 'conclusion': 'success'}]), 'failure')
        self.assertEqual(verdict({'conclusion': 'failure'},
                                 [{'name': GATE, 'conclusion': 'success'}]), 'failure')

    def test_only_current_ready_pr_head_can_receive_a_status(self):
        run = {'head_sha': 'a', 'head_branch': 'topic', 'head_repository': {'id': 1}}
        pull = {'state': 'open', 'draft': False, 'head': {'sha': 'a', 'ref': 'topic', 'repo': {'id': 1}}}
        self.assertTrue(matching_pr(pull, run))
        self.assertFalse(matching_pr(dict(pull, draft=True), run))
        self.assertFalse(matching_pr(pull, dict(run, head_sha='b')))


if __name__ == '__main__':
    unittest.main()
