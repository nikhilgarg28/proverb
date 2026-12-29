"""Print the English, Lean declaration and corpus cases for a spec rule."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from rule_inventory import HERE, inventory, spec_rules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rule")
    args = parser.parse_args()

    spec = spec_rules()
    if args.rule not in spec:
        parser.error(f"unknown spec rule {args.rule}")
    status = inventory().get(args.rule)
    if status is None:
        parser.error(f"{args.rule} has no recorded status")

    chapter, english = spec[args.rule]
    print(f"{args.rule} — {chapter.name}\n\n{english}\n")
    print(status["status"])
    if status["note"]:
        print(status["note"])
    if not status["lean"]:
        return

    print("\nLean declaration and corpus case names\n", flush=True)
    rule = json.dumps(args.rule)
    code = (
        "import Reference.FinishTests\n"
        f"#print {status['lean']}\n"
        f"#eval Reference.Shared.Sample.programsUsing {rule}\n"
    )
    with tempfile.TemporaryDirectory() as directory:
        query = Path(directory) / "ShowRule.lean"
        query.write_text(code)
        subprocess.run(["lake", "env", "lean", str(query)], cwd=HERE, check=True)


if __name__ == "__main__":
    main()
