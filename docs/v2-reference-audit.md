# Compiled reference for DufetelleMath 2.0.0

## Source and coverage

The reference is commit `7395b5dcade087a4b2b0604acdfe42903c66ac52`.
It descends from the calibrated flux branch at `c2d250a), the
positive-factor and Heston branch at `5f265a9`, and the head of the strong
existence PR at `f797d39`. The tree of the current remote main
(`fb02832`) equals the tree at `5f265a9`. The subsequent local
certification commits supply the newer uniqueness results. [PR #1](https://github.com/dufeteller/dufetelle-math/pull/1) · [PR #2](https://github.com/dufeteller/dufetelle-math/pull/2)

The tag `v1.0.0` resolves to `75b5a57a3e8d6a538d4306cd58774877766b1ba4`.
The historical compatibility files record 8,654 public declarations and
1,627 historical modules in their respective scopes. The documentation
tree at `419315e` contains 1,723 HTML pages for project modules under the
library prefixes used by the documentation check. The tree also includes
the rendered dependencies. [Historical compatibility inputs](../verification/audit/README.md)

The new inventory imports every source module of the configured Lake
libraries, including compatibility modules outside the umbrella imports.
This required compiling 49 additional targets beyond the previous
verification build. There are 2,344 modules and 18,457 kernel
declarations, with 12,193 public names, 5,137 internal names and 1,127
private names. These are engineering visibility counts. Some
compiler-generated declarations have public Lean names. The vendored
fixed-point library and the examples are included in the audited
environment. The license notice records provenance for the vendored
material. [License notice](../LICENSE-NOTICE.md)

The reference contains all 1,435 names from the earlier strong-realization
and uniqueness audit. The only transitive axioms in the complete scan
are `propext`, `Classical.choice` and `Quot.sound`.
The [machine-readable reference](../verification/baselines/library-v2-reference.json)
records the source digest, pinned versions, declaration totals and
the fingerprint of the protected contract.

## Reproduction and guarantees

Run `python3 scripts/library_inventory.py` from the checkout with the
pinned toolchain and dependencies. It writes the following data under
`verification/local/library-inventory/`.

- `modules.jsonl.gz` records the imports and their modifiers as stored by
  Lean. It also names each exported environment extension with its total
  entries.
- `declarations.jsonl.gz` records owners, names, visibility, kinds,
  universes, rendered types, available source positions and docstrings,
  structure fields, selected instance and attribute data, direct
  dependencies in types and bodies, and transitive axiom sets.
- `summary.json` records the source digest and coverage. The historical
  strong-realization names are checked against the compiled inventory.

The reference compares public names and the older audited names, with type
fingerprints that preserve user binder names, binder kinds and universes.
It also records definition fingerprints, structure fields, instances,
coercions and membership in the global simp set. Module moves may preserve
the same declaration and its historical import path. The historical
interface and G0 checks remain part of the verification command.

The axiom gate is independent of searches of source text. For an
unexpected axiom, the exporter reports the offending declaration and
follows compiled dependencies when the required body data are present.
For semantic review, consult the full elaborated types and the fields
behind the assumptions. Structural fingerprint checks supplement that
review.

The current inventory includes source locations for 11,790 declarations
and docstrings for 5,643. Source locations and body data are reported
where Lean exposes them. The extension inventory, instance priorities,
coercion information and simp membership provide a starting point for
compatibility tests of effective notation and elaboration.

## Initial architectural findings

The project import graph has 4,721 internal edges and is acyclic.
`Foundations` has 113 modules and no import edge into `LSV`.
The `LSV` prefix still contains 2,218 of the 2,344 modules, with
4,407 edges within that prefix. This concentration obscures some
mathematical infrastructure that has a broader scope than the application.

The median module has 96 source lines and two direct internal imports.
There are 123 modules with no declarations of their own, including
umbrella imports and compatibility shims. There are 50 modules with
no internal importers, including existing Heston entry points. The
number of importers is a measure of present usage. Compatibility exposure
and scientific utility require separate review.

The module `LSV.Classical.OriginalPeriodicExistence` has 40 direct internal
importers. The largest first-party file in this scan is
`LSV.Heston.Estimates.PeriodicMoments` with 1,940 lines. Those observations
identify review priorities. They do not determine the correct boundaries
of a refactor.

The graph lists 71 `LSV` modules whose transitive imports contain no
other `LSV` module. This is a conservative starting set for relocation.
For example, the discrete Gronwall estimate, the equality of product
sections and the results on convergence of pairings can be investigated
independently of the financial equations.

The type fingerprints also nominate five groups of public theorems with
matching types. Examples include the two finite-grid telescoping
identities and two formulations of the weak density root chain. The
duplicate Haar-measure instance propositions need particular care because
moving them can affect instance search. Check proof uses, type elaboration
and imports before consolidating any candidate.

Run `python3 scripts/analyze_library.py` after the compiled inventory to
reproduce the graph metrics and candidate lists. A clean-build and local
recompilation comparison will use matching commands and the same pinned
environment before the release candidate is accepted.
