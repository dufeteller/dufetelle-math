#!/usr/bin/env python3
"""Check local Markdown links without treating code examples as links."""

from __future__ import annotations

import re
import subprocess
import sys
import unicodedata
from pathlib import Path
from urllib.parse import unquote, urlsplit

LINK = re.compile(r"!?\[[^\]]*\]\((<[^>]+>|[^)\s]+)(?:\s+[^)]*)?\)")


def visible_markdown(text: str) -> str:
    """Remove fenced code, indented code, and inline code spans."""
    lines = text.splitlines()
    kept: list[str] = []
    fence_char = None
    fence_size = 0
    for line in lines:
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
        if fence_char is not None:
            if marker and marker.group(1)[0] == fence_char and len(marker.group(1)) >= fence_size:
                fence_char = None
            continue
        if marker:
            fence_char, fence_size = marker.group(1)[0], len(marker.group(1))
            continue
        if line.startswith("    ") or line.startswith("\t"):
            continue
        kept.append(line)
    text = "\n".join(kept)
    return re.sub(r"(`+).*?\1", "", text)


def heading_ids(text: str) -> set[str]:
    ids: set[str] = set()
    counts: dict[str, int] = {}
    for heading in re.findall(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$", text, re.MULTILINE):
        heading = re.sub(r"!?\[([^]]*)\]\([^)]*\)", r"\1", heading)
        heading = re.sub(r"<[^>]*>", "", heading).lower()
        chars = []
        for char in heading:
            if char.isspace():
                chars.append("-")
            elif char == "_" or char == "-" or unicodedata.category(char)[0] in {"L", "N"}:
                chars.append(char)
        base = "".join(chars).strip("-")
        index = counts.get(base, 0)
        counts[base] = index + 1
        ids.add(base if index == 0 else f"{base}-{index}")
    ids.update(re.findall(r"<a\s+(?:id|name)=['\"]([^'\"]+)", text, re.IGNORECASE))
    return ids


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    files = subprocess.check_output(
        ["git", "-C", str(root), "ls-files", "--", "*.md"], text=True
    ).splitlines()
    problems: list[str] = []
    checked = 0
    for rel in files:
        source = root / rel
        source_text = visible_markdown(source.read_text(encoding="utf-8"))
        for match in LINK.finditer(source_text):
            target = match.group(1).strip("<>")
            parsed = urlsplit(target)
            if parsed.scheme or parsed.netloc:
                continue
            raw_path = unquote(parsed.path)
            if raw_path.startswith("/"):
                destination = root / raw_path.lstrip("/")
            elif raw_path:
                destination = source.parent / raw_path
            else:
                destination = source
            checked += 1
            if not destination.exists():
                problems.append(f"{rel}: missing local link target {target}")
                continue
            fragment = unquote(parsed.fragment)
            if fragment.startswith("L") and fragment[1:].isdigit():
                if destination.is_file() and int(fragment[1:]) > len(destination.read_text(encoding="utf-8").splitlines()):
                    problems.append(f"{rel}: line anchor outside {raw_path}: {fragment}")
            elif fragment and destination.suffix.lower() in {".md", ".markdown"}:
                target_text = visible_markdown(destination.read_text(encoding="utf-8"))
                if fragment not in heading_ids(target_text):
                    problems.append(f"{rel}: missing heading anchor {target}")
    print(f"Checked {checked} local Markdown links in {len(files)} files.")
    for problem in problems:
        print(problem, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
