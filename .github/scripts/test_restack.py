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
        return [' '.join(line.split()[:2 if line.startswith('stays') else 1])
                for line in done.stdout.splitlines()]

    def join(self, branch, edit=None):
        """Merge main into a branch, with a change made in the merge commit."""
        self.git('switch', '-q', branch)
        self.git('merge', '-q', '--no-commit', '--no-ff', 'main')
        if edit:
            Path(self.folder, edit).write_text('edit\n')
            self.git('add', '.')
        self.git('commit', '-q', '-m', f'join {branch}')
        self.heads[branch] = self.git('rev-parse', 'HEAD')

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
        self.assertEqual(self.restack('a', ['c', 'b']), ['stays b', 'stays c'])
        for branch in 'bc':
            self.assertEqual(self.git('rev-parse', branch), self.heads[branch])

    def test_a_branch_that_joined_main_brings_nothing_of_main_back(self):
        self.git('switch', '-q', 'main')
        self.commit('added', 'main')
        self.join('b')
        self.git('switch', '-q', 'main')
        self.git('revert', '--no-edit', 'HEAD')
        self.merge('a')
        self.assertEqual(self.restack('a', ['b']), ['b'])
        self.assertEqual(self.own('main', 'b'), ['b1', 'b2'])
        self.assertEqual(self.git('ls-tree', '--name-only', 'b'), 'file')

    def test_a_merge_of_more_than_two_stays(self):
        self.git('switch', '-q', 'b')
        for one in 'xy':
            self.git('branch', one)
            self.git('switch', '-q', one)
            self.commit(one, one)
            self.git('switch', '-q', 'b')
        self.commit('b3')
        self.git('merge', '-q', '-m', 'three', 'x', 'y')
        self.git('switch', '-q', 'main')
        self.merge('a')
        self.assertEqual(self.restack('a', ['b']), ['stays b'])

    def test_a_change_made_in_a_merge_commit_is_not_lost(self):
        self.git('switch', '-q', 'main')
        self.commit('added', 'main')
        for edit in ('main', 'new'):  # what main brought, and a file of its own
            with self.subTest(edit):
                self.git('branch', '-q', '-f', 'joined', 'b')
                self.join('joined', edit)
                self.git('switch', '-q', '-c', f'top-{edit}')
                self.heads['top'] = self.commit('top')
        self.merge('a')
        self.assertEqual(self.restack('a', ['top-main', 'joined', 'top-new', 'b']),
                         ['b', 'stays joined', 'stays top-main', 'stays top-new'])
        self.assertEqual(self.git('rev-parse', 'joined'), self.heads['joined'])


if __name__ == '__main__':
    unittest.main()
