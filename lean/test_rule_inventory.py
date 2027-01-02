"""Tests of what rule_inventory.py asks of a branch."""
import unittest

from rule_inventory import branch_problems, check_revisions, digest, named_rfcs, table_rules

OUTSIDE = {"status": "outside the fragment", "lean": "", "note": ""}
NOTED = OUTSIDE | {"note": "No threads."}
APPLIES = {"status": "applies, not modelled", "lean": "", "note": "Later."}
PARTLY = {"status": "partly", "lean": "Model.rule", "note": ""}
LINE = {"rfc": "0300", "left": ""}


class Branch(unittest.TestCase):
    def problems(self, old, new, old_line=None, line=None, reworded=(), built=None):
        """`old` and `new` are the English text and the row of one rule."""
        def table(value):
            return {} if value is None else {"r": value}
        old_text, old_row = old or (None, None)
        return branch_problems(
            table(old_text and ("spec", old_text)), table(("spec", new[0])), table(old_row), table(new[1]),
            table(old_line), table(line), set(reworded), built is not None, set(built or ()))

    def test_a_design_lists_a_new_rule(self):
        self.assertTrue(self.problems(None, ("new", OUTSIDE)))
        self.assertFalse(self.problems(None, ("new", OUTSIDE), line=LINE))
        self.assertTrue(self.problems(None, ("new", APPLIES), line=LINE))

    def test_a_design_lists_a_changed_rule_and_not_a_reworded_one(self):
        for row in (OUTSIDE, APPLIES, PARTLY):
            self.assertTrue(self.problems(("old", row), ("new", row)))
            self.assertFalse(self.problems(("old", row), ("new", row), line=LINE))
            self.assertFalse(self.problems(("old", row), ("new", row), reworded=["r"]))

    def test_a_build_finishes_or_says_what_is_left(self):
        self.assertTrue(self.problems(("x", OUTSIDE), ("x", OUTSIDE), LINE, LINE, built=["0300"]))
        self.assertFalse(self.problems(("x", OUTSIDE), ("x", OUTSIDE), LINE, LINE, built=["0299"]))
        self.assertFalse(self.problems(("x", OUTSIDE), ("x", OUTSIDE), LINE, LINE | {"left": "Loops."},
                                       built=["0300"]))
        self.assertFalse(self.problems(("old", PARTLY), ("new", PARTLY), built=["0300"]))
        for row, wrong in ((OUTSIDE, True), (APPLIES, True), (NOTED, False), (PARTLY, False)):
            self.assertEqual(bool(self.problems(("x", OUTSIDE), ("x", row), LINE, built=["0300"])), wrong)
        self.assertTrue(self.problems(("x", APPLIES), ("x", APPLIES), LINE))

    def test_a_step_of_a_longer_build_answers_for_some_rules(self):
        spec = {rule: ("spec", "x") for rule in "ab"}
        rows = {rule: NOTED for rule in "ab"}
        left, empty = LINE | {"left": "Later steps."}, LINE

        def step(old, new):
            return branch_problems(spec, spec, rows, rows, old, new, set(), True, {"0300"})
        self.assertFalse(step({"a": left, "b": left}, {"b": left}))
        self.assertTrue(step({"a": left, "b": left}, {"a": left, "b": left}))
        self.assertTrue(step({"a": left, "b": empty}, {"b": empty}))

    def test_older_rows_are_left_alone(self):
        for row in (OUTSIDE, APPLIES):
            self.assertFalse(self.problems(("x", row), ("x", row), built=["0300"]))
        self.assertTrue(self.problems(("x", OUTSIDE), ("x", APPLIES)))
        self.assertTrue(self.problems(("x", PARTLY), ("x", OUTSIDE)))

    def test_a_modelled_rule_is_reviewed_again_by_its_build(self):
        import rule_inventory
        recorded = rule_inventory.revisions
        rule_inventory.revisions = lambda: {"r": (digest("old"), "Model.rule")}
        self.addCleanup(setattr, rule_inventory, "revisions", recorded)
        spec = {"r": (rule_inventory.HERE.parent / "spec" / "x.md", "new")}
        check_revisions(spec, {"r": PARTLY}, {"r": LINE})
        with self.assertRaisesRegex(ValueError, "English changed"):
            check_revisions(spec, {"r": PARTLY}, {})


class Names(unittest.TestCase):
    def test_rfcs_that_a_build_names(self):
        body = "## Kind\n\nBuild. Not RFC 0001.\n\n## What authorizes it\r\n\r\nRFCs 0236, 0237 and 0238.\n\n## Verification\n\nRFC 0002\n"
        self.assertEqual(named_rfcs(["Build RFC 0240 (#12345)"], "Cells (RFC 0217)", body),
                         {"0240", "0217", "0236", "0237", "0238"})
        self.assertEqual(named_rfcs(["Fix a test"], "", ""), set())

    def test_rules_of_an_rfc_table(self):
        rfc = "## Rules\n| `a.b` | `litmus/x` |\n## Reworded rules\n| Rule |\n|---|\n| `c.d` |\n"
        self.assertEqual(table_rules(rfc, "Reworded rules"), {"c.d"})


if __name__ == "__main__":
    unittest.main()
