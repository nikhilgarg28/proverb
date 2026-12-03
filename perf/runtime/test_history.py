"""Regression tests for history integrity and misleading comparison prevention."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import history
import report


class History(unittest.TestCase):
    def test_fingerprint_ignores_clock_observation_but_detects_config_change(self):
        machine = {'runner_id': 'one', 'os': {'kernel': 'a'}, 'execution': {'allowed_cpus': [0]},
                   'observed': {'cpu_mhz_at_start': 2300}}
        original = history.fingerprint(machine)
        machine['observed']['cpu_mhz_at_start'] = 3100
        self.assertEqual(original, history.fingerprint(machine))
        machine['os']['kernel'] = 'b'
        self.assertNotEqual(original, history.fingerprint(machine))
        machine['os']['kernel'] = 'a'
        machine['execution']['allowed_cpus'] = [0,1]
        self.assertNotEqual(original, history.fingerprint(machine))

    def test_quota_uses_strictest_visible_ancestor(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'child').mkdir()
            (root/'cpu.max').write_text('200000 100000')
            (root/'child/cpu.max').write_text('max 100000')
            self.assertEqual(history.cpu_quota(root, '0::/child')['effective_cores'], 2)
            (root/'child/cpu.max').write_text('50000 100000')
            self.assertEqual(history.cpu_quota(root, '0::/child')['effective_cores'], .5)
            self.assertIsNone(history.cpu_quota(root, '2:cpu:/x')['effective_cores'])

    def test_unavailable_counters_are_not_zero(self):
        values, running = history.parse_perf('<not supported>;;cycles;0;100.00\n123;;instructions;20;95.00\n')
        self.assertIsNone(values['cycles'])
        self.assertEqual(values['instructions'], 123)
        self.assertEqual(running['instructions'], 95)
        with patch('history.shutil.which', return_value=None):
            result = history.counters('perf', [], Path('/unused'))
        self.assertEqual(result['status'], 'unavailable')
        self.assertIsNone(result['values']['instructions'])

    def test_matched_round_ratios_and_missing_baseline(self):
        jobs = []
        for config, times in [('c', [1,10,100]), ('proverb-release', [2,40,800])]:
            jobs.append({'name': config, 'algorithm': 'fib', 'variant': 'idiomatic', 'config': config,
                         'comparison': 'same-algorithm', 'samples': [
                             {'round': i, 'seconds': t, 'calls': 4} for i,t in enumerate(times)]})
        history.add_ratios(jobs)
        self.assertEqual(jobs[0]['relative_to_c']['median'], 1)
        self.assertEqual(jobs[1]['relative_to_c']['round_ratios'], [2,4,8])
        self.assertEqual(jobs[1]['relative_to_c']['median'], 4)
        history.add_ratios(jobs[1:])
        self.assertIsNone(jobs[1]['relative_to_c'])

    def test_append_preserves_bytes_and_rejects_duplicate_or_partial_log(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory)/'log.jsonl'
            history.append_record(log, {'run_id': 'first'})
            before = log.read_bytes()
            history.append_record(log, {'run_id': 'second'})
            self.assertTrue(log.read_bytes().startswith(before))
            with self.assertRaises(ValueError):
                history.append_record(log, {'run_id': 'first'})
            log.write_text('{"run_id": "broken"}')
            with self.assertRaises(ValueError):
                history.append_record(log, {'run_id': 'third'})

    def test_series_split_on_machine_source_inputs_and_reference_changes(self):
        run = {'machine': {'runner_id': 'one', 'configuration_fingerprint': 'a'}, 'harness_sha256': 'h',
               'targets': {}, 'cc': 'gcc1', 'rustc': 'rust1', 'measurement': {}, 'proverb_revision': 'rev1'}
        job = {'name': 'fib', 'source_sha256': 'source1', 'workload_sha256': 'input1', 'relative_to_c': None}
        key = report.series_key(run, job)
        run['proverb_revision'] = 'rev2'
        self.assertEqual(key, report.series_key(run, job))
        for field, value in [('cc','gcc2'), ('machine', {'runner_id':'one','configuration_fingerprint':'b'})]:
            changed = copy.deepcopy(run); changed[field] = value
            self.assertNotEqual(key, report.series_key(changed, job))
        for field in ['source_sha256', 'workload_sha256']:
            changed = copy.deepcopy(job); changed[field] = 'changed'
            self.assertNotEqual(key, report.series_key(run, changed))

    def test_suite_answers_match_independent_oracles(self):
        import run
        run.prepare_reference()
        suite = json.loads(Path(__file__).with_name('suite.json').read_text())
        for program in suite['programs']:
            for n, answer in program['checks'] + program['optimized_checks']:
                self.assertEqual(run.reference(program['id'], n), answer)
            self.assertEqual([run.reference(program['id'], program['input']-i) for i in range(4)], program['expected'])


if __name__ == '__main__':
    unittest.main()
