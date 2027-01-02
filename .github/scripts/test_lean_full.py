import unittest

from lean_full import last_passed
from main_schedule import finished


def run(sha, conclusion):
    return {'headSha': sha, 'conclusion': conclusion, 'databaseId': sha}


class Due(unittest.TestCase):
    def test_only_an_earlier_finished_schedule_counts(self):
        run = dict(run_number=5, event='schedule', status='completed', conclusion='failure',
                   path='.github/workflows/lean-full.yml')
        workflow = 'lean-full.yml'
        self.assertTrue(finished(run, 6, workflow))
        self.assertFalse(finished(run, 5, workflow))
        self.assertFalse(finished(dict(run, event='workflow_dispatch'), 6, workflow))
        self.assertFalse(finished(dict(run, status='in_progress'), 6, workflow))
        self.assertFalse(finished(dict(run, conclusion='cancelled'), 6, workflow))


class LastPassed(unittest.TestCase):
    def test_a_run_that_skipped_the_comparisons_is_not_a_pass(self):
        jobs = {'skip': ['skipped', 'skipped'], 'bad': ['success', 'failure'], 'good': ['success', 'success']}
        of = lambda r: [{'name': n, 'conclusion': c} for n, c in zip(('kernel', 'types (32)'), jobs[r['headSha']])]
        runs = [run('skip', 'success'), run('bad', 'failure'), run('good', 'success')]
        self.assertEqual(last_passed(runs, of), 'good')
        self.assertIsNone(last_passed(runs[:2], of))


if __name__ == '__main__':
    unittest.main()
