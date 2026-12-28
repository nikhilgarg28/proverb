"""Run with python3 -m unittest discover -s examples -p test_check_scenarios.py."""

import unittest

from check_scenarios import HERE, compare


class ScenarioTests(unittest.TestCase):
    def setUp(self):
        src = HERE / "hashmap" / "src"
        self.spec = (src / "spec.prvb").read_bytes()
        self.impl = (src / "impl.prvb").read_bytes()

    def test_nested_block_in_a_proof(self):
        start, end = compare("hashmap", self.spec, self.impl)[0]
        opening = self.impl.index(b"{", start, end)
        changed = self.impl[:opening + 1] + b"\n            { _ }" + self.impl[opening + 1:]
        self.assertEqual(len(compare("hashmap", self.spec, changed)), 2)

    def test_protected_bytes_and_unfilled_holes(self):
        for old, new in (
            (b"fn overwrite<", b"fn other<"),
            (b"put(&mut m, k, first);", b""),
            (b"put(&mut m, k, second);", b"put(&mut m, k, first);"),
            (b"prove!(r === Some(second))", b"prove!(true)"),
            (b"prove!(r === Some(second))", b"prove!(r === Some(second)) "),
            (b"prove!(r === Some(second))", b"prove!(r === Some(second))\n        by { _ };"),
        ):
            with self.subTest(change=old, replacement=new):
                changed = self.impl.replace(old, new)
                self.assertNotEqual(changed, self.impl)
                with self.assertRaises(ValueError):
                    compare("hashmap", self.spec, changed)
        with self.assertRaises(ValueError):
            compare("hashmap", self.spec, self.spec)
        with self.assertRaises(ValueError):
            compare("hashmap", b"", self.impl)
