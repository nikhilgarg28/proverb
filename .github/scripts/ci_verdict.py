"""Only the PR caller publishes the required merge-ready check."""
import json
import os

REQUIRED = ('scope', 'repository', 'runtime', 'website')
IMPLEMENTATION = ('incremental', 'reproducible-linux-c', 'arm-linux', 'model',
                  'model-proofs', 'model-types')


def problems(results, compile_time_approved):
    scope = results['scope']['outputs'].get('skip_implementation')
    require = set(REQUIRED)
    if scope == 'false':
        require.update(IMPLEMENTATION)
        if not compile_time_approved:
            require.add('compile-time')
    elif scope != 'true':
        yield 'scope did not publish a validation decision'
    for job in (*REQUIRED, *IMPLEMENTATION, 'compile-time'):
        result = results[job]['result']
        if result != 'success' and (job in require or result != 'skipped'):
            yield f'{job} returned {result}'


if __name__ == '__main__':
    errors = list(problems(json.loads(os.environ['RESULTS']),
                          os.environ['APPROVED_COMPILE_TIME_CHANGE'] == 'true'))
    if errors:
        raise SystemExit('\n'.join(errors))
