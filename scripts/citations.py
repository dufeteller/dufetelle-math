"""Offline attribution for results actually used from DufetelleMath."""
from functools import lru_cache
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=1)
def catalogue():
    return json.loads((ROOT / "science/citations.json").read_text(encoding="utf-8"))


def references(name, module):
    """Distinguish reuse of the implementation from reuse of a paper's result."""
    if module and module.split(".")[0] == "FixedPointTheorems":
        return {"third_party": "third_party/fixed-point-theorems/PROVENANCE.md"}
    data = catalogue()
    result = {"software": data["works"]["software"]["doi"]}
    if name in data["results"]:
        link = data["results"][name]
        result["research"] = data["works"][link["work"]]["doi"]
        if link["locator"]:
            result["locator"] = link["locator"]
    return result


def citation(name, module):
    data = catalogue()
    refs = references(name, module)
    if "third_party" in refs:
        return {"name": name, **refs}
    record = {"name": name, "author": data["author"], "orcid": data["orcid"],
              "software": data["works"]["software"],
              "archived_release": data["works"]["release_240"]}
    if "research" in refs:
        link = data["results"][name]
        record["research"] = dict(data["works"][link["work"]], locator=link["locator"])
    if (ROOT / ".git").exists():
        try:
            revision = subprocess.check_output(
                ["git", "rev-parse", "--verify", "HEAD"], cwd=ROOT, text=True,
                stderr=subprocess.DEVNULL).strip()
        except (OSError, subprocess.CalledProcessError):
            pass
        else:
            record["checkout"] = "https://github.com/dufeteller/dufetelle-math/tree/" + revision
    return record
