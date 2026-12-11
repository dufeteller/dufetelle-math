#!/usr/bin/env python3
"""Reconcile source theorem commands with the compiled library and the review ledger."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
import gzip
import json
from pathlib import Path
import re
import subprocess

from library_inventory import OUT, ROOT, json_rows, project_sources, source_digest

REVIEW = ROOT / "verification/review"
REFERENCE = REVIEW / "reference-2.0.tsv.gz"
DECISIONS = {
    "already_general", "extract_imports", "generalize", "extract_generic_lemma", "specific", "open",
}
COMMAND = re.compile(
    r"(?m)^[^\S\n]*(?:(?:@\[[^\]\n]+\]|(?:private|protected|public|noncomputable|local|scoped))\s+)*"
    r"(?P<kind>theorem|lemma)\s+(?P<name>[^\s({\[:]+)"
)
INSTANCE_COMMAND = re.compile(
    r"(?m)^[^\S\n]*(?:(?:@\[[^\]\n]+\]|(?:private|protected|public|noncomputable|local|scoped))\s+)*"
    r"(?P<keyword>instance)\b"
)
IGNORED = re.compile(r'/-|--[^\n]*|"(?:(?:\\.)|[^"\\])*"')
COMMENT = re.compile(r"/-|-/")


def strip_comments_and_strings(source: str) -> str:
    """Mask Lean comments, including nested block comments, and preserve line offsets."""
    pieces = []
    end = 0
    while match := IGNORED.search(source, end):
        pieces.append(source[end:match.start()])
        stop = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                delimiter = COMMENT.search(source, stop)
                if delimiter is None:
                    raise ValueError("Unclosed Lean block comment")
                depth += 1 if delimiter[0] == "/-" else -1
                stop = delimiter.end()
        pieces.append(re.sub(r"[^\n]", " ", source[match.start():stop]))
        end = stop
    return "".join(pieces) + source[end:]


def family_and_discipline(module: str, catalogue: dict) -> tuple[str, str, str]:
    if module in catalogue:
        return catalogue[module]
    root, _, rest = module.partition(".")
    first = rest.partition(".")[0]
    if root == "LSV" and rest and "." in rest:
        family = ".".join(module.split(".")[:-1])
    else:
        family = module
    if root == "FixedPointTheorems":
        return family, "Fixed point theory", "module"
    if root in {"Foundations", "DufetelleMath"} and first:
        return family, first, "module"
    hints = (
        (r"Martingale|Brownian|Filtration|ConditionalExpectation|Coupling", "Probability"),
        (r"Mollif|Convolution|Measure|Density|Integral", "Measure theory"),
        (r"Sobolev|WeakDerivative|Differenti|Entropy|Coerciv", "Analysis"),
        (r"Euler|Tightness|Compactness", "Numerical analysis"),
        (r"Resolvent|Parabolic|Generator|Fokker", "Partial differential equations"),
        (r"Calibrat|Heston|PositiveFactor|Variance", "Mathematical finance"),
    )
    for pattern, discipline in hints:
        if re.search(pattern, module):
            return family, discipline, "module hint"
    return family, "", "unclassified"


def proposition_instances(module: str, source: str, by_location: dict):
    """Find authored instance commands elaborated as kernel theorems."""
    for match in INSTANCE_COMMAND.finditer(source):
        line = source.count("\n", 0, match.start("keyword")) + 1
        for row in by_location.get((module, line), ()):
            yield module, line, row["user_name"]


def source_propositions(paths: dict[str, Path], by_location: dict):
    owned = set(paths.values())
    tracked = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT, text=True)
    for rel in filter(None, tracked.split("\0")):
        path = ROOT / rel
        if path not in owned and COMMAND.search(strip_comments_and_strings(path.read_text(encoding="utf-8"))):
            raise ValueError(f"Named theorem outside Lake's configured libraries: {rel}")
    for module, path in paths.items():
        source = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for match in COMMAND.finditer(source):
            yield module, source.count("\n", 0, match.start("name")) + 1, match["name"].removeprefix("_root_.")
        yield from proposition_instances(module, source, by_location)


def check_reference(rows: list[dict], replacements: dict[str, tuple[str, str]], reference: Path) -> None:
    with gzip.open(reference, "rt", encoding="utf-8", newline="") as stream:
        keys = [(row["module"], row["name"]) for row in csv.DictReader(stream, delimiter="\t")]
    original = set(keys)
    if not keys or len(original) != len(keys):
        raise ValueError(f"Empty or duplicate entries in {reference}")
    current = {(row["module"], row["name"]): row for row in rows}
    previous_names = defaultdict(list)
    for key in original:
        previous_names[key[1]].append(key)

    moved = set()
    for previous, replacement in replacements.items():
        matches = previous_names[previous]
        if len(matches) != 1 or matches[0] in current:
            raise ValueError(f"Replacement has no unique retired reference entry: {previous}")
        if not previous.startswith("_private.") and previous != replacement[1]:
            raise ValueError(f"Replacement drops a historical public name: {previous}")
        moved.add(matches[0])
    if missing := original - current.keys() - moved:
        raise ValueError(f"{len(missing)} untracked reference declarations: {sorted(missing)[:20]}")

    reviewed = sum(current[key]["status"] != "inventoried" for key in original & current.keys())
    reviewed += len(moved)
    print(f"Reference 2.0.0: {reviewed}/{len(original)} reviewed, "
          f"{len(original) - reviewed} pending ({len(moved)} with a recorded replacement).")


def generate(inventory: Path, output: Path, ledger: Path, reference: Path) -> None:
    paths = project_sources()
    snapshot = json.loads((inventory / "summary.json").read_text(encoding="utf-8"))
    compiled_modules = {row["module"] for row in json_rows(inventory / "modules.jsonl.gz")}
    if compiled_modules != paths.keys() or snapshot["source_sha256"] != source_digest(paths):
        raise ValueError("The compiled inventory does not match the current library sources")

    by_location = defaultdict(list)
    by_module = defaultdict(list)
    for row in json_rows(inventory / "declarations.jsonl.gz"):
        if row["kind"] == "theorem":
            by_module[row["module"]].append(row)
            if row["location"] is not None:
                by_location[row["module"], row["location"]["line"]].append(row)
    for row in json_rows(inventory / "variants.jsonl.gz"):
        if not row["selected"] and row["kind"] == "theorem":
            by_module[row["module"]].append({**row, "user_name": row["name"], "visibility": "public"})


    compiled_names = {row["name"] for rows in by_module.values() for row in rows}
    reviews = {}
    replacements = {}
    for review in json_rows(ledger):
        key = review["module"], review["name"]
        if key in reviews:
            raise ValueError(f"Duplicate review entry: {key}")
        status = review["status"]
        if (status not in {"reviewed", "migrated"} or review["decision"] not in DECISIONS
                or not review["justification"] or not review["discipline"]):
            raise ValueError(f"Invalid review decision for {key}")
        if status == "migrated" and review.get("canonical") not in compiled_names:
            raise ValueError(f"Migration of {key} has no compiled canonical theorem")
        if (previous := review.get("previous")) and previous != "—":
            if previous in replacements:
                raise ValueError(f"Reference declaration has multiple replacements: {previous}")
            replacements[previous] = key
        reviews[key] = review
    catalogue = {}
    for entry in json.loads(
        (ROOT / "FORMALIZED_RESULTS_SELECTION.json").read_text(encoding="utf-8")
    ):
        module = entry["file"].removesuffix(".lean").replace("/", ".")
        catalogue.setdefault(module, (entry["title"], entry["group"], "catalogue"))

    fields = ("family", "name", "module", "line", "visibility", "discipline", "classification",
              "status", "decision", "justification", "model_hypotheses", "dependencies", "canonical")
    rows = []
    errors = []
    seen = set()
    for module, line, short_name in source_propositions(paths, by_location):
        matches = [r for r in by_location[module, line]
                   if r["user_name"] == short_name or r["user_name"].endswith("." + short_name)]
        if not matches:
            matches = [r for r in by_module[module] if r["user_name"] == short_name
                       or r["user_name"].endswith("." + short_name)]
        if len(matches) != 1:
            errors.append((module, line, short_name, [r["name"] for r in matches]))
            continue
        declaration = matches[0]
        key = module, declaration["name"]
        if key in seen:
            errors.append((module, line, short_name, ["duplicate source match"]))
            continue
        seen.add(key)
        family, discipline, classification = family_and_discipline(module, catalogue)
        row = dict(family=family, name=key[1], module=module, line=line,
                   visibility=declaration["visibility"], discipline=discipline,
                   classification=classification, status="inventoried")
        if review := reviews.pop(key, None):
            row.update({field: review[field] for field in fields if field in review},
                       classification="reviewed")
        rows.append(row)
    if errors or reviews:
        raise ValueError(f"{len(errors)} source/Lean mismatches: {errors[:25]}; "
                         f"review entries absent from source: {list(reviews)[:25]}")

    check_reference(rows, replacements, reference)

    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, delimiter="\t", lineterminator="\n", restval="—")
        writer.writeheader()
        writer.writerows(sorted(rows, key=lambda row: (
            not row["module"].startswith("LSV."), row["family"], row["module"], row["line"]
        )))
    counts = Counter(row["status"] for row in rows)
    reviewed = len(rows) - counts["inventoried"]
    print(f"{len(paths)} library modules, {len(rows)} authored source propositions, "
          f"{sum(row['module'].startswith('LSV.') for row in rows)} in LSV, "
          f"{reviewed} reviewed, {counts['migrated']} historical theorems migrated.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, default=OUT)
    parser.add_argument("--output", type=Path, default=REVIEW / "inventory.tsv")
    parser.add_argument("--ledger", type=Path, default=REVIEW / "decisions.jsonl")
    parser.add_argument("--reference", type=Path, default=REFERENCE)
    args = parser.parse_args()
    generate(args.inventory, args.output, args.ledger, args.reference)


if __name__ == "__main__":
    main()
