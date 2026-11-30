#!/usr/bin/env bash
# Generate the elaborated declaration dependency graph and compress its CSVs.
set -euo pipefail

script_dir=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
project_root=$(CDPATH= cd -- "$script_dir/.." && pwd -P)
cd -- "$project_root"

for command_name in lean lake gzip; do
  command -v "$command_name" >/dev/null 2>&1 || {
    printf 'audit-declarations: missing required command: %s\n' "$command_name" >&2
    exit 1
  }
done

lake env lean scripts/DeclarationDependencyGraph.lean
gzip -n -f verification/local/declaration-dependencies.csv verification/local/declaration-nodes.csv
printf 'Declaration dependency graph: verification/local/declaration-dependencies.csv.gz\n'
printf 'Declaration nodes: verification/local/declaration-nodes.csv.gz\n'
