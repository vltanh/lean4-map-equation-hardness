"""Run the project's declaration audit and reject unexpected axioms."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(source, report):
    expected = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("Empty or duplicate entries in Audit.lean")
    found = set()
    for line in report.splitlines():
        match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if match is None:
            if line.strip():
                raise ValueError(f"Unexpected Lean output: {line}")
            continue
        name, items = match.groups()
        actual = {item.strip() for item in items.split(",")} if items else set()
        if actual - ALLOWED:
            raise ValueError(f"{name} uses unexpected axioms {actual - ALLOWED}")
        if name in found:
            raise ValueError(f"Duplicate report for {name}")
        found.add(name)
    if found != set(expected):
        raise ValueError(f"Mismatched declaration names: {found ^ set(expected)}")
    return len(found)


if __name__ == "__main__":
    result = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    count = verify((ROOT / "Audit.lean").read_text(), result.stdout)
    print(f"Verified {count} declarations. Allowed axioms: {', '.join(sorted(ALLOWED))}.")
