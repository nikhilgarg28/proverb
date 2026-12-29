"""Regression tests for the paired compiler measurement."""

import unittest
from unittest.mock import patch

import compare_checks as checks


class ComparisonTests(unittest.TestCase):
    def test_body_edit_needs_one_recheck(self):
        for changed in (0, 1, 2):
            with self.subTest(rechecked=changed):
                original = (checks.HERE / "bplus/src/main.prvb").read_bytes()
                seen = []
                counts = iter([(24, 0), (0, 24), (changed, 24 - changed)])

                def sample(driver, package, mode, work, *, sysroot):
                    self.assertEqual(sysroot, "root")
                    seen.append((package / "src/main.prvb").read_bytes())
                    new, old = next(counts)
                    return {"stages": [
                        {"stage": "typed-body", "recomputed": new, "reused": old}
                    ]}

                modes = ["fresh", "unchanged", "edited"]
                with patch.object(checks, "compile_sample", sample):
                    if changed == 1:
                        checks.check_pair("driver", "bplus", modes, False, "root")
                    else:
                        with self.assertRaisesRegex(ValueError, "unexpected edited work"):
                            checks.check_pair("driver", "bplus", modes, False, "root")
                self.assertEqual(seen[:2], [original, original])
                self.assertNotEqual(seen[2], original)
                self.assertEqual(seen[2].replace(b"    let _ = 0u8;\n", b"", 1), original)

    def test_cpu_and_wall_use_their_own_paired_differences(self):
        pairs = [
            {
                "base": {"fresh": {"total_ms": base, "child_cpu_ms": 10}},
                "head": {"fresh": {"total_ms": head, "child_cpu_ms": 9}},
            }
            for base, head in [(1, 12), (10, 11), (20, 23)]
        ]
        wall = checks.summarize(pairs, "fresh")
        self.assertEqual(wall["paired_delta_ms"], 3)
        cpu = checks.summarize(pairs, "fresh", "child_cpu_ms")
        self.assertEqual(cpu["paired_delta_ms"], -1)
