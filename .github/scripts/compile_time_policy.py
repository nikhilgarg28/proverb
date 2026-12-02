"""Honor the current PR's compile-time-change label on a restack CI dispatch."""
import json
import os
import sys


def approved(pulls, repository, branch, head):
    return any(
        p.get('state') == 'open'
        and p.get('base', {}).get('ref') == 'main'
        and p.get('head', {}).get('repo', {}).get('full_name') == repository
        and p.get('head', {}).get('ref') == branch
        and p.get('head', {}).get('sha') == head
        and any(label.get('name') == 'compile-time-change' for label in p.get('labels', []))
        for p in pulls
    )


if __name__ == '__main__':
    allowed = approved(json.load(sys.stdin), os.environ['GITHUB_REPOSITORY'],
                       os.environ['GITHUB_REF_NAME'], os.environ['GITHUB_SHA'])
    print('approved=' + str(allowed).lower())
