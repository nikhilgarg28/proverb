import unittest

from lean_full import is_due, last_passed


def run(sha, conclusion):
    return {'headSha': sha, 'conclusion': conclusion, 'databaseId': sha}


class Due(unittest.TestCase):
    def test_a_commit_is_checked_once(self):
        self.assertTrue(is_due('schedule', []))
        self.assertTrue(is_due('schedule', [run('a', 'cancelled')]))
        self.assertFalse(is_due('schedule', [run('a', 'failure')]))
        self.assertFalse(is_due('schedule', [run('a', 'success')]))
        self.assertTrue(is_due('workflow_dispatch', [run('a', 'success')]))


class LastPassed(unittest.TestCase):
    def test_a_run_that_skipped_the_comparisons_is_not_a_pass(self):
        jobs = {'skip': ['skipped', 'skipped'], 'bad': ['success', 'failure'], 'good': ['success', 'success']}
        of = lambda r: [{'name': n, 'conclusion': c} for n, c in zip(('kernel', 'types (32)'), jobs[r['headSha']])]
        runs = [run('skip', 'success'), run('bad', 'failure'), run('good', 'success')]
        self.assertEqual(last_passed(runs, of), 'good')
        self.assertIsNone(last_passed(runs[:2], of))


if __name__ == '__main__':
    unittest.main()
