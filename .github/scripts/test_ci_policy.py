import unittest

from ci_verdict import IMPLEMENTATION, REQUIRED, problems
from main_schedule import finished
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
