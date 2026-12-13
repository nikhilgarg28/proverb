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

    def test_job_specific_cgroup_path_does_not_split_machine_series(self):
        machine = {"execution": {"cgroup_cpu_quota": {"visible_limits": [
            {"path": "job1", "cpu_max": "200000 100000", "cores": 2}]}}}
        key = history.fingerprint(machine)
        machine["execution"]["cgroup_cpu_quota"]["visible_limits"][0]["path"] = "job2"
        self.assertEqual(key, history.fingerprint(machine))
        machine["execution"]["cgroup_cpu_quota"]["visible_limits"][0]["cpu_max"] = "100000 100000"
        self.assertNotEqual(key, history.fingerprint(machine))

    def test_unavailable_machine_fields_stay_null(self):
        with patch('history.read', return_value=None), patch('history.probe', return_value=None), \
             patch('history.Path.glob', return_value=[]), \
             patch('history.platform.freedesktop_os_release', return_value={}):
            machine = history.machine_metadata('runner', 0)
        self.assertIsNone(machine['cpu']['model'])
        self.assertIsNone(machine['cpu']['max_mhz'])
        self.assertIsNone(machine['cpu']['physical_cores'])
        self.assertIsNone(machine['memory_bytes'])
        self.assertIsNone(machine['virtualization']['vm'])
        self.assertEqual(machine['configuration_fingerprint'], history.fingerprint(machine))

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
            simulated = history.counters('valgrind', [], Path('/unused'))
        self.assertEqual(result['status'], 'unavailable')
        self.assertIsNone(result['values']['instructions'])
        self.assertEqual(simulated['values'], {'simulated_instructions': None})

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

    def test_report_separates_series_and_escapes_metadata(self):
        run = {"run_id": "one", "timestamp_utc": "2026-12-03", "proverb_revision": "abc123",
               "machine": {"runner_id": "<script>alert(1)</script>", "configuration_fingerprint": "config"},
               "harness_sha256": "h", "targets": {}, "cc": "gcc", "rustc": "rust", "measurement": {}}
        job = {"name": "fib", "source_sha256": "s", "workload_sha256": "w", "relative_to_c": None,
               "comparison": "same-algorithm", "median_ns": 10, "q1_ns": 9, "q3_ns": 11}
        run["results"] = [job]
        changed = copy.deepcopy(run); changed["run_id"] = "two"
        changed["results"][0]["source_sha256"] = "new-source"
        result = report.render([run, changed], "time")
        self.assertEqual(result.count('<h2>fib</h2>'), 2)
        self.assertNotIn('<script>', result)
        self.assertIn('&lt;script&gt;', result)
        self.assertIn('No matching observations', report.render([], 'time'))

    def test_variants_have_three_matching_sources(self):
        import run
        suite = json.loads((run.HERE / 'suite.json').read_text())
        ids = {p['id'] for p in suite['programs']}
        self.assertLessEqual(set(suite['extra_variants']), ids)
        for name in ids:
            variants = run.variants(suite, name)
            self.assertEqual(len(variants), len(set(variants)))
            for variant in variants:
                for ext in ('c', 'rs', 'prvb'):
                    path = run.HERE / name / f'{variant}.{ext}'
                    self.assertTrue(path.is_file(), path)
        self.assertIn('pairs', run.variants(suite, 'matmul'))
        self.assertIn('odd', run.variants(suite, 'sieve'))

    def test_suite_answers_match_independent_oracles(self):
        import run
        run.prepare_reference()
        suite = json.loads(Path(__file__).with_name('suite.json').read_text())
        for program in suite['programs']:
            for n, answer in program['checks'] + program['optimized_checks']:
                self.assertEqual(run.reference(program['id'], n), answer)
            self.assertEqual([run.reference(program['id'], program['input']-i) for i in range(4)], program['expected'])

        # Check the explicit wrapping operations against unbounded integers.
        # Paired Fibonacci computes one extra term. Ackermann's largest
        # intermediate in the closed form is the power before subtraction.
        self.assertLess(run.reference("fibonacci", 47), 2**32)
        self.assertLess(8 << 12, 2**32)
        self.assertLess(run.MAX_TRAJECTORY, 2**32)
        self.assertLess(run.COLLATZ[-1], 2**32)

        # Compare every memoized length with the independent, unfused walk.
        lengths = [0, 0]
        for start in range(2, run.BASE["collatz"] + 1):
            x, steps = start, 0
            while x >= start:
                if x & 1:
                    x += (x >> 1) + 1
                    steps += 2
                else:
                    x >>= 1
                    steps += 1
                self.assertLess(x, 2**32)
            length = steps + lengths[x]
            self.assertEqual(length, run.COLLATZ[start] - run.COLLATZ[start - 1])
            lengths.append(length)


if __name__ == '__main__':
    unittest.main()
