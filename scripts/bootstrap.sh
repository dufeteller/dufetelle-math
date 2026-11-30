#!/usr/bin/env bash
# Materialize and verify the pinned dependencies in the Lake manifest.
set -euo pipefail

script_dir=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd -- "$script_dir/.."

for command_name in git lean lake python3; do
  if ! command -v "$command_name" >/dev/null 2>&1; then
    printf 'bootstrap: %s is missing. Install Git, Python 3 and elan.\n' "$command_name" >&2
    exit 1
  fi
done

lake env true
python3 scripts/check_dependency_versions.py
