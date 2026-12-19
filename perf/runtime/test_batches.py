"""A shorter batch should never count as a faster implementation."""
import unittest
from unittest.mock import Mock, patch

from proofs.compare import measure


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
