import unittest

from ci_verdict import IMPLEMENTATION, REQUIRED, problems
from main_schedule import finished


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


if __name__ == '__main__':
    unittest.main()
