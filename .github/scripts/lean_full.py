"""What the `lean-full` workflow asks of GitHub.

`due` prints `run=true` unless a finished run already checked this commit.
A run started by hand is always due. `report` keeps one issue open while the
full run fails on main, listing the commits since the last run that passed.
"""
import json
import os
import subprocess
import sys

TITLE = 'The full Lean run fails on main'


def gh(*args):
    return subprocess.check_output(['gh', *args], text=True)


def runs(*args):
    return json.loads(gh('run', 'list', '--workflow', 'lean-full.yml', '--branch', 'main',
                         '--limit', '40', '--json', 'databaseId,headSha,conclusion', *args))


def is_due(event, finished):
    """`finished` are this commit's earlier runs. A cancelled one checked nothing."""
    return event == 'workflow_dispatch' or not any(
        run['conclusion'] in ('success', 'failure') for run in finished)


def last_passed(earlier, jobs_of):
    """The commit of the newest run whose comparisons ran and passed. A run
    that found nothing new also succeeds, with those jobs skipped."""
    for run in earlier:
        if run['conclusion'] != 'success':
            continue
        jobs = [j for j in jobs_of(run) if j['name'].startswith(('kernel', 'types'))]
        if jobs and all(j['conclusion'] == 'success' for j in jobs):
            return run['headSha']
    return None


def report():
    head, run = os.environ['GITHUB_SHA'], os.environ['GITHUB_RUN_ID']
    url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}"
    found = json.loads(gh('issue', 'list', '--state', 'open', '--search', f'in:title "{TITLE}"',
                          '--json', 'number,title'))
    number = next((str(i['number']) for i in found if i['title'] == TITLE), None)
    if os.environ['PASSED'] == 'true':
        if number:
            gh('issue', 'close', number, '--comment', f'Passed again at {head}: {url}')
        return
    if os.environ['FAILED'] != 'true':
        return
    good = last_passed(runs(), lambda r: json.loads(
        gh('run', 'view', str(r['databaseId']), '--json', 'jobs'))['jobs'])
    if good:
        log = subprocess.check_output(['git', 'log', '--format=- %h %s', f'{good}..{head}'], text=True)
        since = f'Commits since the last run that passed ({good[:10]}):\n\n{log}'
    else:
        since = 'No run among the last 40 passed.'
    body = f'The full run failed at {head}: {url}\n\n{since}'
    if number:
        gh('issue', 'comment', number, '--body', body)
    else:
        gh('issue', 'create', '--title', TITLE, '--body', body)


if __name__ == '__main__':
    if sys.argv[1:] == ['due']:
        event = os.environ['GITHUB_EVENT_NAME']
        finished = [] if event == 'workflow_dispatch' else runs('--commit', os.environ['GITHUB_SHA'])
        print(f"run={'true' if is_due(event, finished) else 'false'}")
    elif sys.argv[1:] == ['report']:
        report()
    else:
        sys.exit('usage: lean_full.py due|report')
