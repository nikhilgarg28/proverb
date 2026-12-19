"""A shorter batch should never count as a faster implementation."""
import unittest
from unittest.mock import Mock, patch

from proofs.compare import measure
from proofs.score import comparison, score


class Batches(unittest.TestCase):
    def test_normalize_both_sides_and_record_the_actual_checksum(self):
        writer = Mock()

        def elapsed(cmd):
            self.assertEqual(cmd[5:], ["9", "9", "8", "7", "6"])
            return {"fast": '{"seconds": 0.02}', "slow": '{"seconds": 0.01}'}[cmd[3]]

        with patch("proofs.compare.subprocess.check_output", side_effect=elapsed):
            measure("0", "case", {"fast": "fast", "slow": "slow"}, 9, [9, 8, 7, 6],
                    {"fast": 16, "slow": 4}, 3, writer)
        fast, slow = [c.args[0] for c in writer.writerow.call_args_list]
        self.assertEqual(fast[3:8], [16, 120, 1250000, 1, 0])
        self.assertEqual(slow[3:8], [4, 30, 2500000, 2, 0])

    def test_score_requires_the_same_work_and_every_distribution(self):
        a = dict(target="native", split="stream", case="lookup", n=10,
                 build="proverb", calls=8, checksum=30, r1_seconds=1)
        b = dict(a, build="rust", calls=4, checksum=15)
        self.assertEqual(comparison(a, b), (0.5, 1, 1))
        with self.assertRaises(ValueError):
            comparison(a, dict(b, checksum=14))
        rows = [a, b, dict(b, build="c")]
        with patch("builtins.print") as output:
            score(rows, "proverb")
            output.assert_any_call("native", "clear lead", "1/1", "lookup")
            score(rows + [dict(r, n=20, r1_seconds=3 if r is a else 1) for r in rows],
                  "proverb")
            output.assert_any_call("native", "within 5% or faster", "0/1")
