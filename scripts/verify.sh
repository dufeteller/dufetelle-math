#!/usr/bin/env bash
# Compile the project and audit the declarations explicitly listed for review.
set -euo pipefail

script_dir=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
project_root=$(CDPATH= cd -- "$script_dir/.." && pwd -P)
cd -- "$project_root"

for command_name in lean lake python3; do
  command -v "$command_name" >/dev/null 2>&1 || {
    printf 'verify: missing required command: %s\n' "$command_name" >&2
    exit 1
  }
done
for required_file in lean-toolchain LSV.lean verification/HestonAxioms.lean verification/IntervalAxioms.lean verification/CorollaryAxioms.lean verification/DirectAxioms.lean verification/AutonomousAxioms.lean verification/V5Axioms.lean verification/CIRAxioms.lean verification/Coexistence.lean verification/DeuxRegimes.lean verification/PositiveFactorAxioms.lean verification/FluxEstimatesAxioms.lean Inspect.lean Verify.lean VendorAudit.lean scripts/check_docs.py scripts/audit_declarations.sh scripts/DeclarationDependencyGraph.lean VerificationImports.lean scripts/MathlibStatementMatches.lean scripts/audit_inventory.py scripts/CheckFoundations.lean scripts/measure_build.py scripts/MainTheoremBaseline.lean scripts/PublicDeclarationBaseline.lean scripts/check_public_baseline.py scripts/check_dependency_versions.py scripts/check_catalogue.py scripts/audit_sources.py scripts/ReadLeanImports.lean verification/audit/main-theorem-baseline.tsv verification/audit/public-declaration-baseline.tsv verification/audit/module-dependency-graph.json Examples.lean Examples/ConstantCoefficients.lean Examples/VariableLocalVariance.lean LSV/OriginalCalibratedWeakExistenceAudit.lean LSV/FormalizedResultsInventoryAudit.lean; do
  [[ -f "$required_file" ]] || {
    printf 'verify: missing project file: %s\n' "$required_file" >&2
    exit 1
  }
done

log_dir="$project_root/verification/local"
mkdir -p -- "$log_dir"
# Remove an old success summary before starting a new run.
rm -f -- "$log_dir/summary.json"
{
  printf 'Toolchain: '
  cat lean-toolchain
  lean --version
  lake --version
} > "$log_dir/versions.txt" 2>&1

run_logged() {
  local log_name=$1
  shift
  printf 'Running %s ...\n' "$log_name"
  if "$@" > "$log_dir/$log_name.txt" 2>&1; then
    printf 'Finished %s.\n' "$log_name"
  else
    printf 'Failed %s; see %s/%s.txt\n' "$log_name" "$log_dir" "$log_name" >&2
    tail -n 60 "$log_dir/$log_name.txt" >&2
    return 1
  fi
}

check_import() {
  printf 'import %s\n#check %s\n' "$1" "$2" | lake env lean --stdin
}

run_logged source-audit python3 scripts/audit_sources.py
run_logged build python3 scripts/measure_build.py "$log_dir/build-resources.json" \
  lake build VerificationImports
run_logged dependency-versions python3 scripts/check_dependency_versions.py
run_logged library-inventory python3 scripts/library_inventory.py
run_logged architecture-boundary python3 scripts/check_architecture.py

run_logged recalibration-v13-manifest python3 scripts/check_recalibration_v13.py
run_logged recalibration-v13-axioms lake env lean verification/RecalibrationV13.lean
run_logged scientific-catalogue python3 scripts/render_science_catalogue.py --check
run_logged permanent-scientific-ids python3 scripts/check_scientific_ids.py
run_logged knowledge-index python3 scripts/knowledge_index.py --check-imports
run_logged knowledge-benchmark python3 scripts/benchmark_knowledge.py
run_logged citation-links python3 scripts/check_citations.py
run_logged disciplined-import check_import DufetelleMath.StochasticCalculus.BrownianCharacterization LSV.FiniteHorizonBrownian
run_logged brownian-compatibility lake env lean verification/BrownianCompatibility.lean
run_logged foundation-boundary lake env lean scripts/CheckFoundations.lean
run_logged g0-entry-import check_import LSV.MainTheorems.CalibratedWeakExistence LSV.OriginalLSVCoefficientValues.calibrated_weak_existence_point
run_logged positive-factor-entry-import check_import LSV.MainTheorems.PositiveFactorCalibratedWeakExistence LSV.PositiveFactor.positive_factor_calibrated_weak_existence
run_logged conditioning-flux-entry-import check_import LSV.Calibration.ConditioningAndFlux LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve.conditional_expectation
run_logged weak-regularity-entry-import check_import LSV.Analysis.WholeSpaceRegularity LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve.price_roots
run_logged time-entropy-entry-import check_import LSV.Time.EntropyAndCompactness LSV.global_entropy_BV_threshold_comparison
run_logged scalar-target-entry-import check_import LSV.Scalar.TargetDiffusion LSV.OriginalLSVCoefficientValues.scalarSDE_exists_strong_solution
run_logged periodic-existence-entry-import check_import LSV.Periodic.WeakExistence LSV.SmoothPeriodicScalarCurve.exists_periodic_probability_curve
run_logged examples lake build Examples
run_logged public-declaration-baseline lake env lean scripts/PublicDeclarationBaseline.lean
run_logged public-declaration-compatibility python3 scripts/check_public_baseline.py
run_logged nonlinear-sources-import check_import LSV.NonlinearSources LSV.bounded_multiplier_L1
run_logged weighted-products-import check_import LSV.WeightedProducts DufetelleMath.MeasureTheory.weighted_products_L1
run_logged weighted-holder-import check_import LSV.WeightedHolderBudgets LSV.nonnegative_memLp_of_power
run_logged density-roots-import check_import LSV.DensityRootStrongConvergence LSV.same_density_all_root_limits
run_logged conditional-law-import check_import LSV.ConditionalExpectationLawTransport LSV.conditionalExpectation_of_pair_law
run_logged tightness-import check_import LSV.TightnessUniformApproximation LSV.isTight_of_uniform_approximation_in_probability
run_logged supermartingale-import check_import LSV.SupermartingaleConstantExpectation DufetelleMath.Probability.supermartingale_martingale_of_constant_expectation
run_logged nonnegative-local-martingale-import check_import LSV.NonnegativeLocalSupermartingale LSV.nonnegative_local_martingale_of_constant_expectation
run_logged catalogue python3 scripts/check_catalogue.py
run_logged signatures lake env lean Inspect.lean
run_logged main-theorem-baseline lake env lean scripts/MainTheoremBaseline.lean
run_logged main-theorem-baseline-diff diff -u \
  verification/audit/main-theorem-baseline.tsv "$log_dir/main-theorem-baseline.tsv"
run_logged axioms lake env lean Verify.lean
run_logged vendor-axioms lake env lean VendorAudit.lean
run_logged main-theorem-axioms lake env lean LSV/OriginalCalibratedWeakExistenceAudit.lean
run_logged inventory-axioms lake env lean LSV/FormalizedResultsInventoryAudit.lean
run_logged heston-axioms lake env lean verification/HestonAxioms.lean
run_logged positive-factor-axioms lake env lean verification/PositiveFactorAxioms.lean
run_logged interval-axioms lake env lean verification/IntervalAxioms.lean
run_logged direct-axioms lake env lean verification/DirectAxioms.lean
run_logged autonomous-axioms lake env lean verification/AutonomousAxioms.lean
run_logged v5-axioms lake env lean verification/V5Axioms.lean
run_logged cir-axioms lake env lean verification/CIRAxioms.lean
run_logged corollary-axioms lake env lean verification/CorollaryAxioms.lean
run_logged corollary-coexistence lake env lean verification/Coexistence.lean
run_logged heston-two-regimes lake env lean verification/DeuxRegimes.lean
run_logged flux-estimates-axioms lake env lean verification/FluxEstimatesAxioms.lean
run_logged declaration-graph ./scripts/audit_declarations.sh
run_logged mathlib-statement-matches lake env lean scripts/MathlibStatementMatches.lean
run_logged declaration-inventory python3 scripts/audit_inventory.py
run_logged docs python3 scripts/check_docs.py

python3 - "$project_root" "$log_dir" <<'PY'
import csv
import gzip
import json
from pathlib import Path
import re
import sys

root, logs = map(Path, sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
issues, axiom_names, counts = [], set(), {}

for name in ("build", "library-inventory", "foundation-boundary", "examples", "public-declaration-baseline", "signatures", "main-theorem-baseline", "axioms", "vendor-axioms", "main-theorem-axioms", "inventory-axioms", "heston-axioms", "positive-factor-axioms", "interval-axioms", "direct-axioms", "autonomous-axioms", "v5-axioms", "cir-axioms", "corollary-axioms", "corollary-coexistence", "heston-two-regimes", "flux-estimates-axioms", "declaration-graph", "docs"):
    text = (logs / (name + ".txt")).read_text(encoding="utf-8")
    if re.search(r"warning: [^\n]*declaration uses .?sorry\b", text):
        issues.append(name + ": Lean reported a declaration with a proof hole")
    if "PANIC" in text:
        issues.append(name + ": compiler PANIC reported despite a zero exit status")

for source_name, log_name in (
    ("Verify.lean", "axioms"),
    ("VendorAudit.lean", "vendor-axioms"),
    ("LSV/OriginalCalibratedWeakExistenceAudit.lean", "main-theorem-axioms"),
    ("LSV/FormalizedResultsInventoryAudit.lean", "inventory-axioms"),
    ("verification/HestonAxioms.lean", "heston-axioms"),
    ("verification/PositiveFactorAxioms.lean", "positive-factor-axioms"),
    ("verification/IntervalAxioms.lean", "interval-axioms"),
    ("verification/DirectAxioms.lean", "direct-axioms"),
    ("verification/AutonomousAxioms.lean", "autonomous-axioms"),
    ("verification/V5Axioms.lean", "v5-axioms"),
    ("verification/CIRAxioms.lean", "cir-axioms"),
    ("verification/CorollaryAxioms.lean", "corollary-axioms"),
):
    source = (root / source_name).read_text(encoding="utf-8")
    output = (logs / (log_name + ".txt")).read_text(encoding="utf-8")
    expected = len(re.findall(r"^\s*#print\s+axioms\s+", source, re.MULTILINE))
    reports = re.findall(r"depends on axioms:\s*\[(.*?)\]", output, re.DOTALL)
    actual = len(reports) + output.count("does not depend on any axioms")
    counts[source_name] = {"requested": expected, "reported": actual}
    if expected == 0 or expected != actual:
        issues.append(source_name + ": missing or unexpected number of axiom reports")
    for report in reports:
        axiom_names.update(name.strip() for name in report.split(",") if name.strip())

unexpected = sorted(axiom_names - allowed)
if unexpected:
    issues.append("Unexpected axioms: " + ", ".join(unexpected))

docs_output = (logs / "docs.txt").read_text(encoding="utf-8")
doc_match = re.search(r"Checked (\d+) local Markdown links in (\d+) files\.", docs_output)
if doc_match is None:
    issues.append("Documentation link check did not report its checked-link counts")
    doc_link_counts = None
else:
    doc_link_counts = {
        "local_links": int(doc_match.group(1)),
        "markdown_files": int(doc_match.group(2)),
    }

graph_output = (logs / "declaration-graph.txt").read_text(encoding="utf-8")
graph_match = re.search(r"Wrote (\d+) declarations and (\d+) dependency edges", graph_output)
if graph_match is None:
    issues.append("Declaration dependency graph did not report its node and edge counts")
    graph_counts = None
else:
    graph_counts = {
        "declarations": int(graph_match.group(1)),
        "direct_dependency_edges": int(graph_match.group(2)),
    }
try:
    nodes_path = logs / "declaration-nodes.csv.gz"
    edges_path = logs / "declaration-dependencies.csv.gz"
    with gzip.open(nodes_path, "rt", encoding="utf-8", newline="") as stream:
        node_reader = csv.reader(stream)
        node_header = next(node_reader, None)
        graph_nodes = {row[0] for row in node_reader}
        actual_nodes = len(graph_nodes)
    local_edges = library_edges = main_theorem_edges = 0
    edge_kind_counts = {"type": 0, "value": 0}
    main_theorem_edge_kinds = {"type": 0, "value": 0}
    with gzip.open(edges_path, "rt", encoding="utf-8", newline="") as stream:
        edge_reader = csv.DictReader(stream)
        if edge_reader.fieldnames != ["declaration", "module", "dependency_kind", "dependency", "dependency_module"]:
            issues.append("Declaration graph has an unexpected CSV schema")
        actual_edges = 0
        for edge in edge_reader:
            actual_edges += 1
            if edge["dependency_kind"] in edge_kind_counts:
                edge_kind_counts[edge["dependency_kind"]] += 1
            if edge["dependency"] in graph_nodes:
                library_edges += 1
            if edge["dependency_module"].startswith("LSV."):
                local_edges += 1
            if edge["declaration"] == "LSV.OriginalLSVCoefficientValues.original_calibrated_weak_existence_point":
                main_theorem_edges += 1
                if edge["dependency_kind"] in main_theorem_edge_kinds:
                    main_theorem_edge_kinds[edge["dependency_kind"]] += 1
    if node_header != ["declaration", "user_name", "module", "visibility", "kind", "value_available"]:
        issues.append("Declaration graph node file has an unexpected CSV schema")
    if graph_counts is not None:
        if actual_nodes != graph_counts["declarations"] or actual_edges != graph_counts["direct_dependency_edges"]:
            issues.append("Declaration graph report counts do not match its compressed CSV files")
        graph_counts["intra_LSV_edges"] = local_edges
        graph_counts["intra_library_edges"] = library_edges
        graph_counts["main_point_theorem_direct_edges"] = main_theorem_edges
        graph_counts["edge_kind_counts"] = edge_kind_counts
        graph_counts["main_point_theorem_edges_by_kind"] = main_theorem_edge_kinds
except (OSError, EOFError, csv.Error, StopIteration) as error:
    issues.append("Could not validate compressed declaration graph: " + str(error))

summary = {
    "status": "passed" if not issues else "failed",
    "scope": "Compilation, historical imports, public declaration types and transitive kernel axioms, an elaborated direct declaration graph, and local Markdown link validation.",
    "limitations": "The declaration graph records direct constant references in elaborated types and values for constants originating in the LSV, foundations and fixed-point libraries; it is an inventory, not a semantic audit. The public baseline includes exported non-internal library declarations. The structural comparison does not prove definitional equivalence. Link validation checks local targets and line/heading anchors, not external URLs or scientific catalogue completeness. These checks do not certify every branch of the book, matching of all hypotheses, mathematical novelty, or a complete code-security audit.",
    "main_theorem_statement_baseline": "matched",
    "public_declaration_baseline": "matched",
    "historical_imports": "matched",
    "foundation_compatibility_imports": "matched",
    "foundation_import_boundary": "verified",
    "dependency_versions": "matched",
    "source_import_cycles": "none detected",
    "catalogue": "matched",
    "build_resources": json.loads((logs / "build-resources.json").read_text(encoding="utf-8")),
    "axiom_report_counts": counts,
    "axioms": sorted(axiom_names),
    "unexpected_axioms": unexpected,
    "documentation_link_check": doc_link_counts,
    "declaration_dependency_graph": graph_counts,
    "compiled_library_inventory": json.loads(
        (logs / "library-inventory/summary.json").read_text(encoding="utf-8")
    ),
    "declaration_inventory": json.loads(
        (logs / "declaration-inventory-summary.json").read_text(encoding="utf-8")
    ),
    "issues": issues,
}
(logs / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print("Verification " + summary["status"] + "; summary: verification/local/summary.json")
for issue in issues:
    print("- " + issue, file=sys.stderr)
sys.exit(1 if issues else 0)
PY
