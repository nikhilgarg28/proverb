"""Check live PR identity and approvals for a restack CI dispatch."""
import json
import os
import sys
from uuid import uuid4


def matches(pull, repository, branch, head):
    source = pull.get('head', {})
    return (pull.get('state') == 'open'
            and pull.get('base', {}).get('ref') == 'main'
            and (source.get('repo') or {}).get('full_name') == repository
            and source.get('ref') == branch
            and source.get('sha') == head)


def approved(pulls, repository, branch, head):
    return any(matches(pull, repository, branch, head)
               and any(label.get('name') == 'compile-time-change' for label in pull['labels'])
               for pull in pulls)


if __name__ == '__main__':
    pull = json.load(sys.stdin)
    identity = (os.environ['GITHUB_REPOSITORY'], os.environ['GITHUB_REF_NAME'], os.environ['GITHUB_SHA'])
    if not matches(pull, *identity) or pull['draft']:
        sys.exit('The restacked revision is no longer the head of a ready PR.')
    labels = {label['name'] for label in pull['labels']}
    print(f"compile_time_change={str(approved([pull], *identity)).lower()}")
    for label in ('expectation-change', 'landing-step'):
        print(f"{label.replace('-', '_')}={str(label in labels).lower()}")
    for field in ('title', 'body'):
        boundary = uuid4().hex
        print(f"pr_{field}<<{boundary}\n{pull[field] or ''}\n{boundary}")
