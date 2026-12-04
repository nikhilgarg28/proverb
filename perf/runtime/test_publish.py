"""Exercise publication against a local bare remote, without GitHub writes."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import publish


class Publication(unittest.TestCase):
    def test_two_runs_append_without_touching_main_and_bad_artifact_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            remote, repo = root/'remote.git', root/'repo'
            def git(*args, cwd=root):
                return subprocess.run(['git', *map(str,args)], cwd=cwd, capture_output=True, text=True, check=True).stdout.strip()
            git('init', '--bare', remote)
            git('init', '-b', 'main', repo)
            git('config', 'user.name', 'test', cwd=repo)
            git('config', 'user.email', 'test@example.com', cwd=repo)
            (repo/'README').write_text('preserve main\n')
            git('add', '.', cwd=repo); git('commit', '-m', 'initial', cwd=repo)
            git('remote', 'add', 'origin', remote, cwd=repo)
            git('push', 'origin', 'main', cwd=repo)
            original = git('rev-parse', 'main', cwd=repo)
            for number in (1,2):
                raw = root/'raw.json'; record_path = root/'record.jsonl'
                raw.write_text(json.dumps({'run_id': f'run-{number}'}))
                record = {'run_id': f'run-{number}', 'artifact': {'sha256': hashlib.sha256(raw.read_bytes()).hexdigest()}}
                record_path.write_text(json.dumps(record)+'\n')
                with patch('publish.report.render', return_value='<html>test</html>'):
                    publish.publish(repo, 'origin', record_path, raw)
            git('fetch', 'origin', cwd=repo)
            records = [json.loads(line) for line in git('show', 'origin/runtime-results:log.jsonl', cwd=repo).splitlines()]
            self.assertEqual([r['run_id'] for r in records], ['run-1','run-2'])
            self.assertEqual(git('rev-parse', 'origin/main', cwd=repo), original)
            self.assertEqual(git('status', '--porcelain', cwd=repo), '')
            raw.write_text('{}')
            with self.assertRaises(ValueError):
                publish.publish(repo, 'origin', record_path, raw)


if __name__ == '__main__':
    unittest.main()
