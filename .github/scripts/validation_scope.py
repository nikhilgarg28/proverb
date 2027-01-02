"""Select the regression corpus for a design-only pull request.

Repository/schema/syntax/expectation checks always run on the proposal tree.
Only implementation regressions use the base corpus, in a separate worktree,
when every changed path is design, documentation, a spike, or CI tooling. Any compiler,
Lean, standard-library or core-fixture change keeps the full proposal corpus.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

CORPORA = ('litmus', 'litmus-packages', 'diagnostics')
DESIGN = ('spec/', 'design/', 'litmus/', 'litmus-packages/')
# Nothing outside `spikes/` depends on one (AGENTS.md).
ALLOWED = DESIGN + ('changelog/', 'issues/', 'diagnostics/', 'examples/', 'spikes/', '.github/')
DOCUMENTS = {'AGENTS.md', 'README.md', 'CHANGELOG.md', 'QUESTIONS.md',
             'lean/Reference/rule-status.tsv', 'lean/Reference/rule-revisions.tsv',
             'lean/Reference/rule-unbuilt.tsv'}


def design_only(paths):
    return (any(p.startswith(DESIGN) for p in paths)
            and all(p in DOCUMENTS or p.startswith(ALLOWED) for p in paths))


def skip_implementation(paths):
    """A design-only range that leaves CI itself alone runs the base's
    compiler and model on the base's corpus: main has checked exactly that."""
    return design_only(paths) and not any(p.startswith('.github/') for p in paths)


def git(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()


def check_chapter13_removals(root, base, head):
    deleted = git(root, 'diff', '--no-renames', '--diff-filter=D', '--name-only',
                  '-z', base, head, '--', 'litmus-chapter13/')
    if not deleted:
        return
    records = git(root, 'diff', '--no-renames', '--diff-filter=AM', '--name-only',
                  '-z', base, head, '--', 'litmus-chapter13-removals/').split('\0')
    missing = []
    for path in filter(None, deleted.split('\0')):
        program = Path(path).stem
        record = f'litmus-chapter13-removals/{program}.md'
        if (program == 'prelude' or record not in records
                or not git(root, 'show', f'{head}:{record}')):
            missing.append(path)
    if missing:
        raise SystemExit('Chapter 13 corpus files disappeared:\n  '
                         + '\n  '.join(missing)
                         + '\nRestore missing files or document each intentional program removal '
                           'under litmus-chapter13-removals/. Keep prelude.json.')


def prepare(root, base, head, destination):
    root = Path(root).resolve()
    head = git(root, 'rev-parse', '--verify', head + '^{commit}')
    # A PR merge checkout can include main commits newer than the event payload.
    base = git(root, 'merge-base', base, head)
    changed = git(root, 'diff', '--no-renames', '--name-only', '-z', base, head).split('\0')
    changed = [p for p in changed if p]
    check_chapter13_removals(root, base, head)
    isolated = design_only(changed)
    selected = root
    if isolated:
        selected = Path(destination).resolve()
        if selected.exists():
            raise ValueError('validation destination must not already exist')
        subprocess.run(['git', '-C', str(root), 'worktree', 'add', '--detach', str(selected), head], check=True)
        for corpus in CORPORA:
            # restore removes newly added files as well as restoring old contents.
            subprocess.run(['git', '-C', str(selected), 'restore', '--source', base,
                            '--staged', '--worktree', '--', corpus], check=True)
    report = {'root': str(selected), 'design_only': isolated,
              'skip_implementation': skip_implementation(changed), 'head': head, 'base': base,
              'pending_semantic_fixtures': [p for p in changed if p.startswith(tuple(c + '/' for c in CORPORA))] if isolated else []}
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base', default='origin/main')
    parser.add_argument('--head', default='HEAD')
    parser.add_argument('--destination', required=True)
    parser.add_argument('--root', default='.')
    args = parser.parse_args()
    report = prepare(args.root, args.base, args.head, args.destination)
    print(json.dumps(report, indent=2))
    if output := os.environ.get('GITHUB_OUTPUT'):
        with open(output, 'a') as f:
            f.write('root=' + report['root'] + '\n')
            f.write('skip_implementation=' + ('true' if report['skip_implementation'] else 'false') + '\n')
    if summary := os.environ.get('GITHUB_STEP_SUMMARY'):
        with open(summary, 'a') as f:
            if report['design_only']:
                f.write('### Design-only validation\n\n'
                        + ('The compiler, the model and the regression corpus are the base\'s, already checked on main, '
                           'so the jobs that only run them are skipped. ' if report['skip_implementation'] else
                           'Compiler/model regressions use the unchanged base fixture corpus. ')
                        + 'Repository, syntax and expectation guards check the full proposal tree. '
                        'The following changed fixtures have **not received full compiler/model regression validation in this run**:\n\n')
                for path in report['pending_semantic_fixtures']:
                    f.write('- `' + path + '`\n')
            else:
                f.write('### Full implementation validation\n\nCompiler/model regressions use all fixtures in this revision.\n')


if __name__ == '__main__':
    main()
