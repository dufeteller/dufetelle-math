#!/usr/bin/env python3
"""Check the selected catalogue against its Lean audit and current environment."""

import hashlib
import json
import re
import sys

from check_public_baseline import LOCAL, ROOT, read_declarations


def main():
    selection = json.loads((ROOT / "FORMALIZED_RESULTS_SELECTION.json").read_text(encoding="utf-8"))
    audit = json.loads((ROOT / "FORMALIZED_RESULTS_AUDIT.json").read_text(encoding="utf-8"))
    catalogue = (ROOT / "FORMALIZED_RESULTS_CATALOG.md").read_text(encoding="utf-8")
    lean_audit = (ROOT / "LSV/FormalizedResultsInventoryAudit.lean").read_text(encoding="utf-8")
    declarations = read_declarations(LOCAL / "public-declaration-baseline.tsv")

    representatives = audit["theorems"]
    expected_names = [entry["name"] for entry in representatives]
    expected_links = [(entry["name"], entry["file"], str(entry["line"])) for entry in representatives]
    selected = [(family["file"], name) for family in selection for name in family["names"]]
    titles = [f"{i}. {family['title']}" for i, family in enumerate(selection, 1)]
    headings = re.findall(r"^### (\d+\..+)$", catalogue, re.MULTILINE)
    links = re.findall(r"^- `([^`]+)`[^\n]*\]\(([^\n]+\.lean)#L(\d+)\)\.", catalogue, re.MULTILINE)
    checked_names = re.findall(r"^#print axioms (\S+)", lean_audit, re.MULTILINE)

    displayed_families = re.findall(r"\*\*(\d+) families\*\*", catalogue)
    displayed_statements = re.findall(r"\*\*(\d+) Lean statements\*\*", catalogue)
    displayed_locations = re.findall(
        r"\[([^\]\n]+\.lean):(\d+)\]\(([^()\n]+\.lean)#L(\d+)\)", catalogue
    )

    issues = []
    if len(selected) != len(representatives) or any(
        file != entry["file"] or not entry["name"].endswith("." + name)
        for (file, name), entry in zip(selected, representatives)
    ) or len(expected_names) != len(set(expected_names)):
        issues.append("Catalogue selection and audit representatives disagree.")
    if len(selection) != audit["selection_families"] or len(representatives) != audit["representatives_checked"]:
        issues.append("Stored audit counts disagree with the catalogue.")
    if displayed_families != [str(len(selection))] or displayed_statements != [str(len(representatives))]:
        issues.append("Markdown catalogue counts differ from the audited counts.")
    for label_file, label_line, target_file, target_line in displayed_locations:
        if (label_file, label_line) != (target_file, target_line):
            issues.append(f"Catalogue link label {label_file}:{label_line} differs from "
                          f"its target {target_file}:{target_line}.")
    if titles != headings:
        issues.append("Markdown family headings differ from the selection.")
    if links != expected_links:
        issues.append("Markdown declaration links differ from the audit entries.")
    if checked_names != expected_names:
        issues.append("Lean axiom checks differ from the audit entries.")
    for entry in representatives:
        name = entry["name"]
        source = (ROOT / entry["file"]).read_bytes()
        if hashlib.sha256(source).hexdigest() != entry["source_sha256"]:
            issues.append(f"Catalogue source digest changed: {entry['file']}")
        source_lines = source.decode("utf-8").splitlines()
        line_index = entry["line"] - 1
        match = None
        if 0 <= line_index < len(source_lines):
            match = re.search(r"\b(?:theorem|lemma)\s+(\S+)", source_lines[line_index])
        if match is None or not ("." + name).endswith("." + match[1].removeprefix("_root_.")):
            issues.append(f"Catalogue source location does not declare {name}.")
        current = declarations.get(name)
        if current is None:
            issues.append(f"Catalogue declaration missing from the current environment: {name}")
            continue
        # Lean renders Name lists as [name, name] without string quotes.
        actual_axioms = current["transitive_axioms"].strip("[]").split(", ")
        if set(filter(None, actual_axioms)) != set(entry["axioms"]):
            issues.append(f"Catalogue axiom set changed: {name}")
    if issues:
        print("\n".join(issues), file=sys.stderr)
        return 1
    print(f"Matched {len(selection)} catalogue families and {len(representatives)} audited statements.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
