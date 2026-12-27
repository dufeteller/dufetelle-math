#!/usr/bin/env python3
"""Render the public scientific catalogue and check that it matches the registry."""

import argparse
from collections import defaultdict

from knowledge_index import read_registry
from library_inventory import ROOT

OUTPUT = ROOT / "science/CATALOGUE.md"
TITLES = {
    "analysis": "Analysis",
    "measure-theory": "Measure theory",
    "probability": "Probability",
    "stochastic-calculus": "Stochastic calculus",
    "stochastic-differential-equations": "Stochastic differential equations",
    "partial-differential-equations": "Partial differential equations",
    "numerical-analysis": "Numerical analysis",
    "mathematical-finance": "Mathematical finance",
    "finance": "Finance",
    "calibration": "Calibration",
}


def render() -> str:
    registry = read_registry()
    buckets = defaultdict(list)
    for result in registry["results"]:
        buckets[result["domain"]].append(result)
    if missing := buckets.keys() - TITLES.keys():
        raise ValueError(f"Unmapped scientific domains: {sorted(missing)}")
    lines = [
        "# Scientific catalogue",
        "",
        "These entries cover major formal results and reusable tools. Their permanent",
        "IDs identify results independently of Lean names and module locations.",
        "The [registry](registry.json) supplies the editorial descriptions.",
        "Lean supplies the precise types, axiom sets and dependencies.",
        "",
        "Levels A and B designate major results and reusable tools. The compiled",
        "index also covers structural and technical declarations.",
        "",
        "[Local lookup and certified signatures](../AI/README.md) ·",
        "[Proof strategies](../AI/PROOF_STRATEGIES.md) · [Limits](../AI/LIMITATIONS.md)",
        "",
    ]
    lines.extend(f"- [{title}](#{title.lower().replace(' ', '-')})"
                 for domain, title in TITLES.items() if domain in buckets)
    for domain, title in TITLES.items():
        if domain not in buckets:
            continue
        lines.extend(["", f"## {title}", ""])
        for entry in sorted(buckets[domain], key=lambda row: (row["tier"], row["title"])):
            module = entry["import_module"]
            label = " · Definition" if entry.get("kind") == "definition" else ""
            source = "../" + module.replace(".", "/") + ".lean"
            lines.extend([
                f"### {entry['title']}", "",
                f"`{entry['id']}` · Level {entry['tier']} · {entry['status'].capitalize()}{label}", "",
                f"**Hypotheses.** {entry['hypotheses']}", "",
                f"**Conclusion.** {entry['conclusion']}", "",
                f"**Formal proof.** {entry['proof']}", "",
                f"**Scope.** {entry['limits']}", "",
                f"Lean declaration `{entry['name']}`",
                f"after `import {module}`. [Lean source]({source})",
                "",
            ])
            if "verified_in_release" in entry:
                lines.extend([f"This result was already indexed in release {entry['verified_in_release']}.", ""])
            if "example" in entry:
                lines.extend([f"[Compiled application]({ '../' + entry['example']})", ""])
            elif "guide" in entry:
                lines.extend([f"[Related Lean applications]({ '../' + entry['guide']})", ""])
    lines.extend(["## Open questions", ""])
    for question in registry["open_questions"]:
        lines.extend([f"### {question['topic']}", "", question["detail"], ""])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = render()
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != text:
            raise SystemExit("Scientific catalogue differs from the registry. Regenerate it.")
    else:
        OUTPUT.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
