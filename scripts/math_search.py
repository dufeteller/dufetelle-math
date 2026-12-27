#!/usr/bin/env python3
"""Query DufetelleMath locally. Output is JSON, including Lean check diagnostics."""

import argparse
from contextlib import closing
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile

from citations import catalogue, citation, references
from knowledge_index import INDEX, REGISTRY, index_configuration, read_registry, sha256, tokenize
from library_inventory import ROOT, project_sources, source_digest

STOP = set("a an and are as at by can does for from how i in is it of on or that the to use which with".split())


def registry_by_id() -> dict:
    return {entry["id"]: entry for entry in read_registry()["results"]}


def ensure_current(index: Path) -> None:
    manifest_path = index / "manifest.json"
    if not manifest_path.is_file():
        raise ValueError("No index. Run scripts/library_inventory.py and scripts/knowledge_index.py.")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if (manifest["schema"] != 1 or manifest["registry_sha256"] != sha256(REGISTRY)
            or manifest["implementation_sha256"] != index_configuration()
            or manifest["source_sha256"] != source_digest(project_sources())):
        raise ValueError("Stale knowledge index. Regenerate it from a current compiled inventory.")


def open_index(index: Path):
    return sqlite3.connect((index / "search.sqlite3").resolve().as_uri() + "?mode=ro", uri=True)


def get(db: sqlite3.Connection, query: str) -> dict:
    row = db.execute("SELECT data FROM declarations WHERE name=? OR scientific_id=?",
                     (query, query)).fetchone()
    if row is None:
        raise ValueError(f"No indexed declaration for {query}. Use search with a partial name.")
    return json.loads(row[0])


def search(db: sqlite3.Connection, query: str, domain: str | None, limit: int,
           include_internal: bool = False) -> list:
    words = sorted(set(tokenize(query)) - STOP)
    if not words:
        return []
    terms = " OR ".join(f'"{word}"*' for word in words)
    rows = db.execute("""
        SELECT d.data
        FROM search JOIN declarations d ON d.name = search.name
        WHERE search MATCH ? AND (? IS NULL OR d.domain = ?)
          AND (? OR d.visibility = 'public')
        ORDER BY CASE WHEN d.name = ? OR d.scientific_id = ? THEN 0 ELSE 1 END,
          bm25(search, 0.0, 9.0, 7.0, 2.0, 0.04), d.name
        LIMIT ?
    """, (terms, domain, domain, include_internal, query, query, limit))
    return [
        {key: declaration[key] for key in ("name", "scientific_id", "domain", "tier",
                                          "sufficient_import", "status")}
        | {"citation_dois": references(declaration["name"], declaration["module"])}
        for declaration in map(lambda row: json.loads(row[0]), rows)
    ]


def reverse(db: sqlite3.Connection, name: str, limit: int) -> dict:
    row = db.execute("SELECT data FROM reverse_dependencies WHERE target=?", (name,)).fetchone()
    data = json.loads(row[0]) if row else {}
    return {kind: {"count": len(data.get(kind, [])), "results": data.get(kind, [])[:limit]}
            for kind in ("statement", "proof")}


def deps(declaration: dict, limit: int) -> dict:
    result = {}
    for kind, field in (("statement", "type_dependencies"), ("proof", "value_dependencies")):
        items = declaration[field]
        result[kind] = ({"count": len(items), "results": items[:limit]} if items is not None
                        else {"count": None, "results": []})
    return result


def strategy(query: str) -> list[dict]:
    recipes = sorted((ROOT / "AI/Recipes").glob("*.md"))
    if not query:
        return [{"recipe": p.stem, "path": str(p.relative_to(ROOT))} for p in recipes]
    tokens = set(tokenize(query)) - STOP
    scored = []
    for path in recipes:
        content = path.read_text(encoding="utf-8")
        score = 2 * len(tokens.intersection(tokenize(path.stem))) + len(tokens.intersection(tokenize(content)))
        if score:
            scored.append((score, path.name, content))
    return [{"path": "AI/Recipes/" + filename, "markdown": content}
            for _, filename, content in sorted(scored, key=lambda row: (-row[0], row[1]))[:3]]


def check_proof(source: Path, timeout: int) -> dict:
    text = source.read_text(encoding="utf-8")
    # Lean diagnoses tactic holes. For anonymous examples, prohibit explicit
    # references to the kernel placeholder too, including quoted names.
    if re.search(r"(?<![\w'])sorryAx(?![\w'])", text):
        return {"ok": False, "diagnostics": "Explicit reference to the kernel proof placeholder."}
    audit = (ROOT / "scripts/CheckLeanProof.lean").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="dufetelle-proof-") as directory:
        driver = Path(directory) / "Check.lean"
        driver.write_text(text + "\n\n" + audit, encoding="utf-8")
        try:
            process = subprocess.run(["lake", "env", "lean", "--json", str(driver)], text=True,
                                     capture_output=True, cwd=ROOT, timeout=timeout, check=False)
        except subprocess.TimeoutExpired:
            return {"ok": False, "diagnostics": f"Lean exceeded the {timeout}s time limit."}
        stdout = process.stdout.replace(str(driver), str(source))
        stderr = process.stderr.replace(str(driver), str(source))
    messages = []
    for line in stdout.splitlines():
        try:
            messages.append(json.loads(line))
        except json.JSONDecodeError:
            messages.append({"data": line})
    texts = [str(message.get("data", "")) for message in messages]
    audited = any("Proof audit completed for" in message for message in texts)
    incomplete = any(re.search(r"uses .?sorry\b|\bsorryAx\b|\bPANIC\b", message) for message in texts)
    ok = process.returncode == 0 and audited and not incomplete
    return {"ok": ok, "lean_exit_code": process.returncode, "audited": audited,
            "incomplete_proof": incomplete, "diagnostics": messages, "stderr": stderr}


def examples(entry: dict | None) -> list[dict]:
    if entry is not None:
        paths = [ROOT / entry["example"]] if "example" in entry else []
    else:
        paths = sorted((ROOT / "Examples").glob("*.lean"))
    return [{"path": str(path.relative_to(ROOT)), "lean": path.read_text(encoding="utf-8")}
            for path in paths]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=INDEX)
    subcommands = parser.add_subparsers(dest="command", required=True)
    found = subcommands.add_parser("search")
    found.add_argument("query")
    found.add_argument("--domain")
    found.add_argument("--internal", action="store_true")
    found.add_argument("--limit", type=int, default=8)
    for command in ("cite", "signature", "imports", "dependencies", "reverse", "card", "related"):
        command_parser = subcommands.add_parser(command)
        command_parser.add_argument("name")
        if command in ("dependencies", "reverse"):
            command_parser.add_argument("--limit", type=int, default=30)
    subcommands.add_parser("examples").add_argument("name", nargs="?")
    subcommands.add_parser("strategy").add_argument("query", nargs="?", default="")
    subcommands.add_parser("open-questions")
    proof = subcommands.add_parser("check-proof")
    proof.add_argument("file", type=Path)
    proof.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    try:
        result = dispatch(args)
    except (OSError, sqlite3.Error, ValueError) as error:
        print(json.dumps({"error": str(error)}, ensure_ascii=False))
        sys.exit(1)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    if args.command == "check-proof" and not result["ok"]:
        sys.exit(1)


def dispatch(args):
    command = args.command
    if command == "check-proof":
        return check_proof(args.file, args.timeout)
    if command == "strategy":
        return strategy(args.query)
    if command == "open-questions":
        return read_registry()["open_questions"]
    if command == "examples" and args.name is None:
        return [str(path.relative_to(ROOT)) for path in sorted((ROOT / "Examples").glob("*.lean"))]
    if command == "cite":
        # Published results are citable even without a local Lean build.
        entries = registry_by_id()
        entry = entries.get(args.name) or next(
            (row for row in entries.values() if row["name"] == args.name), None)
        if entry:
            return citation(entry["name"], entry["import_module"])
        if args.name in catalogue()["results"]:
            return citation(args.name, None)
    ensure_current(args.index)
    with closing(open_index(args.index)) as db:
        if command == "search":
            return search(db, args.query, args.domain, max(1, args.limit), args.internal)
        declaration = get(db, args.name)
        name = declaration["name"]
        if command == "cite":
            return citation(name, declaration["module"])
        if command == "signature":
            return {key: declaration[key] for key in ("name", "universes", "signature",
                                                      "parameters", "conclusion")}
        if command == "imports":
            return {"name": name, "sufficient_import": declaration["sufficient_import"],
                    "project_import_closure": declaration["project_import_closure"],
                    "minimality": "unmeasured"}
        if command == "dependencies":
            return deps(declaration, max(0, args.limit))
        if command == "reverse":
            return reverse(db, name, max(0, args.limit))
        entries = registry_by_id()
        entry = entries.get(declaration["scientific_id"])
        if command == "card":
            return {"declaration": declaration, "editorial": entry,
                    "citations": citation(name, declaration["module"])}
        if command == "related":
            return ([get(db, id_)["name"] for id_ in entry["related"]] if entry
                    else reverse(db, name, 5))
        if command == "examples":
            return examples(entry) if entry else []
    raise ValueError(f"Unknown command {command}")


if __name__ == "__main__":
    main()
