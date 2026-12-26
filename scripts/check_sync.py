"""Cross-check the comparison interface, audit coverage and manuscript index."""
from pathlib import Path
import json
import re
import yaml

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def same(tag, first, second):
    if first != second:
        for entry in first:
            if entry not in second:
                raise ValueError(f"{tag} differs at {entry}")
        for entry in second:
            if entry not in first:
                raise ValueError(f"{tag} lacks {entry}")
        raise ValueError(f"{tag} has different order or multiplicities")


def declarations(text):
    return re.findall(r"^(?:def|inductive|abbrev|structure) .*(?:\n .*)*", text, re.M)


def statements(text):
    return re.findall(r"^theorem [\s\S]*? := by$", text, re.M)


def check_interface():
    config = json.loads(read("Palomar/comparator.json"))
    meta = yaml.safe_load(read("Palomar/formalization.yaml"))
    audit = read("scripts/Audit.lean")
    challenge = read("Palomar/Challenge.lean")
    solution = read("Palomar/Solution.lean")
    same("challenge module", config["challenge_module"], "Palomar.Challenge")
    same("solution module", config["solution_module"], "Palomar.Solution")
    if len(challenge.splitlines()) > 1000 or len(challenge.encode()) > 100 * 1024:
        raise ValueError("Challenge exceeds Palomar size limit")
    for module in re.findall(r"^(?:public )?import (\S+)", challenge, re.M):
        if not module.startswith("Mathlib."):
            raise ValueError(f"Unexpected challenge import {module}")
    names = config["theorem_names"]
    if len(names) != len(set(names)) or not names:
        raise ValueError("Empty or duplicate comparator targets")
    same("definitions", declarations(challenge), declarations(read("MapEquation/Defs.lean")))
    same("statements", statements(challenge), statements(solution))
    same("targets", [n.split(".")[-1] for n in names],
         re.findall(r"^theorem (\w+)", challenge, re.M))
    same("audit targets", names, re.findall(r"\x60\x60(MapEquation\.[\w.]+)", audit))
    same("permitted axioms", set(config["permitted_axioms"]),
         {"propext", "Classical.choice", "Quot.sound"})
    modules = {p.stem for p in (ROOT / "MapEquation").glob("*.lean")}
    imports = {"MapEquation." + m for m in modules} | {"MapEquation", "Palomar.Solution"}
    same("audit modules", imports, set(re.findall(r"^import all (\S+)", audit, re.M)))
    same("module guide", modules,
         set(re.findall(r"\(\.\./MapEquation/(\w+)\.lean\)", read("docs/layout.md"))))
    alignment = meta["alignment"]["statements"]
    same("metadata", names, [s["lean"] for s in alignment])
    for entry in alignment:
        same("metadata module", config["solution_module"], entry["module"])
        same("status", "proved", entry["status"])
        if entry["lean"].removeprefix("MapEquation.") not in read("README.md"):
            raise ValueError(f"Missing README target {entry['lean']}")
    return alignment


def check_paper(alignment):
    main = read("docs/paper/main.tex")
    parts = re.findall(r"\\input\{(sections/[^}]+)\}", main)
    same("section files", sorted(parts),
         sorted("sections/" + p.stem for p in (ROOT / "docs/paper/sections").glob("*.tex")))
    index = read("docs/results.md")
    all_text = main
    numbered = []
    for i, part in enumerate(parts, 1):
        source = read("docs/paper/" + part + ".tex")
        all_text += source
        for j, match in enumerate(re.finditer(
                r"\\begin\{(theorem|lemma|corollary|proposition)\}(?:\[[^\]]+\])?(\\label\{[^}]+\})?",
                source), 1):
            if not match[2]:
                raise ValueError(f"Unlabelled statement in {part}")
            numbered.append((f"{i}.{j}", part))
    same("result index", numbered,
         re.findall(r"^\| \[([0-9.]+)\]\(paper/(sections/[^)]+)\.tex\)", index, re.M))
    labels = re.findall(r"\\label\{([^}]+)\}", all_text)
    if len(set(labels)) != len(labels):
        raise ValueError("Duplicate paper labels")
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", all_text))
    refs.update(x["source"] for x in alignment)
    if refs - set(labels):
        raise ValueError(f"Unknown labels {refs - set(labels)}")
    cites = re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", all_text)
    same("bibliography", {key for item in cites for key in item.split(",")},
         set(re.findall(r"\\bibitem\{([^}]+)\}", read("docs/paper/references.tex"))))
    for name in re.findall(r"\\leanfile\{(\w+)\}", all_text):
        if not (ROOT / f"MapEquation/{name}.lean").is_file():
            raise ValueError(f"Unknown Lean citation {name}")
    for path in [ROOT / "README.md", *(ROOT / "docs").glob("*.md")]:
        for link in re.findall(r"\]\(([^ )]+)\)", path.read_text(encoding="utf-8")):
            if link.startswith(("https://", "http://", "#")):
                continue
            if not (path.parent / link.split("#")[0]).exists():
                raise ValueError(f"{path.name} has a broken link {link}")


if __name__ == "__main__":
    check_paper(check_interface())
    print("Comparison statements, audit, metadata and paper index agree.")
