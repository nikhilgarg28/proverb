"""Print the English, Lean definition and checked corpus cases for a converted rule."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rule")
    args = parser.parse_args()

    lean = Path(__file__).resolve().parent
    marker = f"r[{args.rule}]"
    for chapter in sorted((lean.parent / "spec").glob("*.md")):
        _, found, body = chapter.read_text().partition(marker + "\n")
        if found:
            english = re.split(r"(?m)^(?:r\[|#+ )", body, maxsplit=1)[0].strip()
            break
    else:
        parser.error(f"unknown spec rule {args.rule}")

    pattern = re.compile(rf"(?m)^-- spec: {re.escape(args.rule)}\ndef (\w+)")
    for source in sorted((lean / "Reference").glob("Finish*.lean")):
        if match := pattern.search(source.read_text()):
            definition = match[1]
            break
    else:
        parser.error(f"{args.rule} has no converted definition")

    print(f"{args.rule} — {chapter.name}\n\n{english}\n\nLean definition and corpus case names\n", flush=True)
    rule = json.dumps(args.rule)
    code = (
        "import Reference.FinishTests\n"
        f"#print Reference.Shared.{definition}\n"
        f"#eval Reference.Shared.Sample.programsUsing {rule}\n"
    )
    with tempfile.TemporaryDirectory() as directory:
        query = Path(directory) / "ShowRule.lean"
        query.write_text(code)
        subprocess.run(["lake", "env", "lean", str(query)], cwd=lean, check=True)


if __name__ == "__main__":
    main()
