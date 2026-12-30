"""How `restack.sh` moves stacked branches, on small repositories."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(os.environ.get('RESTACK', Path(__file__).with_name('restack.sh'))).resolve()


class Restack(unittest.TestCase):
    """A stack a <- b <- c <- d of branches with two commits each. All change
    the same line, so that a commit replayed on its own result conflicts."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = folder.name
        self.git('init', '-q', '-b', 'main')
        for key, value in (('name', 'test'), ('email', 'test@example.com')):
            self.git('config', f'user.{key}', value)
        self.commit('start')
        self.git('switch', '-q', '-c', 'alone')
        self.commit('alone', 'other')
        self.git('switch', '-q', 'main')
        self.heads = {}
        for branch in 'abcd':
            self.git('switch', '-q', '-c', branch)
            self.commit(f'{branch}1')
            self.heads[branch] = self.commit(f'{branch}2')

    def git(self, *arguments):
        done = subprocess.run(['git', *arguments], cwd=self.folder, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, (arguments, done.stdout, done.stderr))
        return done.stdout.strip()

    def commit(self, text, file='file'):
        Path(self.folder, file).write_text(text + '\n')
        self.git('add', '.')
        self.git('commit', '-q', '--allow-empty', '-m', text)
        return self.git('rev-parse', 'HEAD')

    def merge(self, branch, way='squash'):
        """As GitHub's three buttons do, and where that conflicts with what a
        merge before it left, the branch wins."""
        self.git('switch', '-q', '--detach', 'main')
        if way == 'merge':
            self.git('merge', '-q', '--no-ff', '-m', f'merge {branch}', branch)
        elif way == 'rebase':
            self.git('cherry-pick', f'main..{branch}')
        else:
            self.git('merge', '-q', '--squash', '-X', 'theirs', branch)
            self.git('commit', '-q', '--allow-empty', '-m', f'squash {branch}')
        self.git('branch', '-f', 'main', 'HEAD')

    def restack(self, merged, branches):
        self.git('switch', '-q', '--detach', 'main')
        olds = [self.heads[branch] for branch in merged]
        done = subprocess.run([SCRIPT, 'main', *olds, '--', *branches],
                              cwd=self.folder, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        return [line.split()[:2] if line.startswith('conflict') else line.split()[0]
                for line in done.stdout.splitlines()]

    def own(self, base, branch):
        return self.git('log', '--reverse', '--format=%s', f'{base}..{branch}').split()

    def test_each_way_to_merge_leaves_only_what_is_new(self):
        for way in ('merge', 'squash', 'rebase'):
            with self.subTest(way):
                self.setUp()
                self.merge('a', way)
                self.assertEqual(self.restack('a', ['d', 'c', 'alone', 'b']), ['b', 'c', 'd'])
                self.assertEqual(self.own('main', 'b'), ['b1', 'b2'])
                self.assertEqual(self.own('b', 'c'), ['c1', 'c2'])
                self.assertEqual(self.own('main', 'd'), ['b1', 'b2', 'c1', 'c2', 'd1', 'd2'])
                self.assertEqual(self.own('main', 'alone'), ['alone'])

    def test_several_merges_in_a_row(self):
        for order in ('abc', 'bac', 'acb'):
            with self.subTest(order):
                self.setUp()
                for branch in order:
                    self.merge(branch)
                self.git('switch', '-q', 'main')
                self.commit('c2')  # what the three have together, in any order
                self.assertEqual(self.restack(order, ['d', 'alone']), ['d'])
                self.assertEqual(self.own('main', 'd'), ['d1', 'd2'])

    def test_a_merged_branch_that_is_still_open_stays(self):
        self.merge('a')
        self.assertEqual(self.restack('a', ['a']), [])
        self.assertEqual(self.git('rev-parse', 'a'), self.heads['a'])

    def test_a_conflict_leaves_the_branch_and_those_on_top(self):
        self.merge('a')
        self.git('switch', '-q', 'main')
        self.commit('something else')
        self.assertEqual(self.restack('a', ['c', 'b']), [['conflict', 'b'], ['conflict', 'c']])
        for branch in 'bc':
            self.assertEqual(self.git('rev-parse', branch), self.heads[branch])


if __name__ == '__main__':
    unittest.main()
