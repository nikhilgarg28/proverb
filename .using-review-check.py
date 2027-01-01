from pathlib import Path
from subprocess import PIPE, STDOUT, run

patch = ".using-review-control.patch"
command = ["cargo", "test", "-j", "2", "-p", "proverb-driver", "--test", "build_commands", "--"]

def test(*filters):
    result = run([*command, *filters, "--test-threads=1"], cwd="compiler",
                 stdout=PIPE, stderr=STDOUT, text=True)
    print("\n".join(result.stdout.splitlines()[-130:]), flush=True)
    return result

trial = test("fallible_using", "using_head_permissions_and_linear_owners")
assert trial.returncode == 0, "the updated matrix failed"
print("Updated runtime and diagnostic matrix passed.", flush=True)
run(["git", "apply", "--reverse", patch], check=True)
try:
    baseline = test("using_head_permissions_and_linear_owners")
    assert baseline.returncode == 101, "the unchanged compiler did not fail the new test"
    assert "using_head_permissions_and_linear_owners ... FAILED" in baseline.stdout
    for message in (
        "no local of type `Wait` is in scope for this call",
        "without the permission its scope takes back",
        "a linear value would be discarded here",
    ):
        assert message in baseline.stdout, message
    print("The unchanged compiler failed on all three requested diagnostics.", flush=True)
finally:
    run(["git", "apply", patch], check=True)
