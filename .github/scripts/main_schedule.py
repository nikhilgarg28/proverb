"""Select the main revision range after the workflow's concurrency lock is held."""
import json
import os
import re
import subprocess
from urllib.parse import urlencode


def api(path, **query):
    if query:
        path += '?' + urlencode(query)
    return json.loads(subprocess.check_output(['gh', 'api', path], text=True))


def finished(run, before, workflow=None):
    return (run['run_number'] < before and run['event'] == 'schedule'
            and run['status'] == 'completed' and run['conclusion'] in ('success', 'failure')
            and (workflow is None or run['path'].split('@', 1)[0] == f'.github/workflows/{workflow}'))


def main():
    repo = os.environ['GITHUB_REPOSITORY']
    actions = f'repos/{repo}/actions'
    workflow, job_name = os.environ['WORKFLOW'], os.environ['WORK_JOB']
    head = os.environ['GITHUB_SHA']
    before = int(os.environ['GITHUB_RUN_NUMBER'])
    # Query by job name so days of idle ticks cannot hide the last actual run.
    checks = api(f'repos/{repo}/commits/{head}/check-runs',
                 check_name=job_name, status='completed', filter='all', per_page=100)
    for check in checks['check_runs']:
        if check['conclusion'] not in ('success', 'failure', 'timed_out'):
            continue
        match = re.search(r'/actions/runs/(\d+)(?:/|$)', check['details_url'] or '')
        if match and finished(api(f'{actions}/runs/{match[1]}'), before, workflow):
            print(f'run=false\nbase={head}')
            return
    runs = api(f'{actions}/workflows/{workflow}/runs', branch='main', event='schedule',
               status='completed', per_page=100)['workflow_runs']
    base = next((run['head_sha'] for run in runs if finished(run, before)
                 and run['head_sha'] != head), None)
    if base is None:
        base = subprocess.check_output(
            ['git', 'rev-list', '--max-parents=0', head], text=True).splitlines()[0]
    print(f'run=true\nbase={base}')


if __name__ == '__main__':
    main()
