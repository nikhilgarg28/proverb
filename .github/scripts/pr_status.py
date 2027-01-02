"""Publish the same PR status for regular CI and a restack dispatch."""
import json
import os
import re
import subprocess
from urllib.parse import urlencode

CONTEXT = 'Proverb CI'
GATE = 'validate / merge-ready'


def api(path, *options):
    return json.loads(subprocess.check_output(['gh', 'api', path, *options], text=True))


def matching_pr(pull, run):
    return (pull['state'] == 'open' and not pull['draft']
            and (pull['head']['repo'] or {}).get('id') == run['head_repository']['id']
            and pull['head']['ref'] == run['head_branch']
            and pull['head']['sha'] == run['head_sha'])


def verdict(run, jobs):
    return ('success' if run['conclusion'] == 'success'
            and any(job['name'] == GATE and job['conclusion'] == 'success' for job in jobs)
            else 'failure')


def main():
    with open(os.environ['GITHUB_EVENT_PATH'], encoding='utf-8') as event:
        run = json.load(event)['workflow_run']
    repo = f"repos/{os.environ['GITHUB_REPOSITORY']}"
    head = run['head_sha']
    if run['event'] == 'workflow_dispatch':
        match = re.fullmatch(r"Restacked PR ([1-9][0-9]*)", run['display_title'])
        if not match:
            return
        candidates = [api(f'{repo}/pulls/{match[1]}')]
    elif run['pull_requests']:
        candidates = [api(f"{repo}/pulls/{p['number']}") for p in run['pull_requests']]
    else:
        owner = run['head_repository']['owner']['login']
        query = urlencode({'state': 'open', 'head': f"{owner}:{run['head_branch']}"})
        candidates = api(f'{repo}/pulls?{query}')
    if not any(matching_pr(pull, run) for pull in candidates):
        return

    # A newer run at the same revision may carry different label approvals.
    # Its verdict takes precedence over a completed run awaiting this reporter.
    workflow = f"{repo}/actions/workflows/ci.yml/runs?head_sha={head}&per_page=100"
    for other in api(workflow)['workflow_runs']:
        if other['id'] == run['id'] and other['run_attempt'] > run['run_attempt']:
            return
        if (other['run_number'] > run['run_number']
                and other['head_branch'] == run['head_branch']
                and other['head_repository']['id'] == run['head_repository']['id']
                and ((other['event'] == 'pull_request' and other['actor']['login'] != 'github-actions[bot]'
                      and other['display_title'] != 'Ignored PR label' and other['conclusion'] != 'skipped')
                     or (other['event'] == 'workflow_dispatch'
                         and re.fullmatch(r"Restacked PR [1-9][0-9]*", other['display_title'])))):
            return

    jobs = api(f"{repo}/actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")
    state = verdict(run, jobs['jobs'])
    api(f'{repo}/statuses/{head}', '-f', f'state={state}', '-f', f'context={CONTEXT}',
        '-f', f"target_url={run['html_url']}", '-f',
        f"description={'All applicable PR checks passed' if state == 'success' else 'PR validation did not pass'}")


if __name__ == '__main__':
    main()
