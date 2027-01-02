"""Select the main revision range after the workflow's concurrency lock is held."""
import json
import os
import re
import subprocess
import sys
from urllib.parse import urlencode

AUTOMATIC = ('push', 'schedule')
FINISHED = ('success', 'failure', 'timed_out')


def api(path, **query):
    if query:
        path += '?' + urlencode(query)
    return json.loads(subprocess.check_output(['gh', 'api', path], text=True))


def finished(run, before, workflow):
    return (run['run_number'] < before and run['event'] in AUTOMATIC
            and run['status'] == 'completed' and run['conclusion'] in FINISHED
            and run['path'].split('@', 1)[0] == f'.github/workflows/{workflow}')


def worked(jobs, names):
    return any(job['name'] in names and job['conclusion'] in FINISHED for job in jobs)


def previous_base(runs, jobs_for, names, before, workflow):
    for run in sorted(runs, key=lambda run: run['run_number'], reverse=True):
        if finished(run, before, workflow) and worked(jobs_for(run), names):
            return run['head_sha']
    return None


def main():
    repo = os.environ['GITHUB_REPOSITORY']
    actions = f'repos/{repo}/actions'
    workflow = os.environ['WORKFLOW']
    names = {os.environ['WORK_JOB'], os.environ['LEGACY_JOB']}
    head = os.environ['GITHUB_SHA']
    before = int(os.environ['GITHUB_RUN_NUMBER'])

    # Many idle ticks can hide the last actual run in the workflow's history.
    # Find completed work directly by job name on the revision being tested.
    for job_name in sorted(names):
        checks = api(f'repos/{repo}/commits/{head}/check-runs',
                     check_name=job_name, status='completed', filter='all', per_page=100)
        print(f"Read {checks['total_count']} completed checks named {job_name} on {head}.",
              file=sys.stderr)
        for check in checks['check_runs']:
            if check['conclusion'] not in FINISHED:
                continue
            match = re.search(r'/actions/runs/(\d+)(?:/|$)', check['details_url'] or '')
            if match and finished(api(f'{actions}/runs/{match[1]}'), before, workflow):
                print(f'run=false\nbase={head}')
                return

    def jobs_for(run):
        attempt = run['run_attempt']
        return api(f"{actions}/runs/{run['id']}/attempts/{attempt}/jobs", per_page=100)['jobs']

    runs = api(f'{actions}/workflows/{workflow}/runs', branch='main',
               status='completed', per_page=100)['workflow_runs']
    base = previous_base(runs, jobs_for, names, before, workflow)
    if base is None:
        base = subprocess.check_output(['git', 'rev-parse', f'{head}^'], text=True).strip()
    print(f'run={str(base != head).lower()}')
    print(f'base={base}')


if __name__ == '__main__':
    main()
