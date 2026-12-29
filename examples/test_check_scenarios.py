"""Run with python3 -m unittest discover -s examples -p test_check_scenarios.py."""

import unittest

from check_scenarios import HERE, compare


class ScenarioTests(unittest.TestCase):
    def setUp(self):
        src = HERE / "hashmap" / "src"
        self.spec = (src / "spec.prvb").read_bytes()
        self.impl = (src / "impl.prvb").read_bytes()

    def test_nested_block_in_a_proof(self):
        first, *rest = compare("hashmap", self.spec, self.impl)
        start, end = first
        opening = self.impl.index(b"{", start, end)
        inserted = b"\n            { _ }"
        changed = self.impl[:opening + 1] + inserted + self.impl[opening + 1:]
        shifted = [(start, end + len(inserted))]
        shifted.extend((a + len(inserted), b + len(inserted)) for a, b in rest)
        self.assertEqual(compare("hashmap", self.spec, changed), shifted)

    def test_protected_first_fit_claim(self):
        src = HERE / "allocators" / "src"
        spec = (src / "spec.prvb").read_bytes()
        impl = (src / "impl.prvb").read_bytes()
        compare("allocators", spec, impl)
        weaker = impl.replace(b"prove!(chosen <= limit)", b"prove!(chosen <= chosen)")
        with self.assertRaisesRegex(ValueError, "first_fit"):
            compare("allocators", spec, weaker)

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
