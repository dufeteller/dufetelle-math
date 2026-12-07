# DufetelleMath 2.0 audit and comparison

The measurements below describe the qualified candidate before the
canonical-name migration. The
[declaration rename manifest](../verification/declaration-renames.json)
records the subsequent changes of spelling and the required type and axiom
checks. See the [migration guide](MIGRATION_2.0.md) for client updates.

## Scientific interface and axioms

The checked baseline is `7395b5dcade087a4b2b0604acdfe42903c66ac52`.
All 12,193 protected public declarations retain their compiled types and
recorded metadata. The contract also checks public definition bodies, with
a relocation-aware normalization for private module prefixes. The
rectangle Fourier isometry is an example where a private helper acquired a
different module prefix while its source stayed unchanged. Every earlier
module remains available as an import. The independent historical check
verifies the 8,654 declaration interfaces and 1,627 historical modules
protected by the older release audit.

| Compiled inventory | Reference | 2.0.0 preparations |
| --- | ---: | ---: |
| Project modules | 2,344 | 2,415 |
| Declarations selected in combined import environment | 18,457 | 18,469 |
| Public names | 12,193 | 12,205 |
| Protected declarations from the recent strong-realization and uniqueness audits | 1,435 | 1,435 |

The candidate selected-declaration inventory and the extra audit of 115
overlapping occurrences found only `propext`, `Classical.choice` and
`Quot.sound`. Overlapping compiled occurrences belong mostly to generated
equations and congruence lemmas. The two historical versions of Brownian
relative completion keep their existing typeclass binder names. Both delegate
to the same reusable argument. A direct compatibility check
exercises the original named measurable-space argument. A relocation renames a private module prefix
only when that relocation appears in the verified import manifest.

[Reference audit](v2-reference-audit.md) ·
[Permanent scientific IDs](../verification/baselines/scientific-ids.json) ·
[Non-regression tool](../scripts/library_inventory.py) ·
[Architectural rules](../ARCHITECTURE.md)

Across 56 mapped imports, 45 proof files moved byte for byte and nine
kept their complete non-import bodies. The remaining two migrations split
the Brownian record from its characterization and share the relative
completion proof. Licence files and vendored sources match the reference.
[Compatibility example](../verification/BrownianCompatibility.lean)

## Import closure comparison

These counts give transitive imports of other project modules measured in the
compiled environment. Lean and Mathlib imports are outside this metric.

| Entry | Historical total | Focused 2.0 total | Historical LSV dependencies | Focused LSV dependencies |
| --- | ---: | ---: | ---: | ---: |
| Finite-horizon Brownian record | 435 | 0 | 384 | 0 |
| Brownian characterization | 435 | 12 | 384 | 0 |
| Brownian martingale identities | 436 | 1 | 385 | 0 |
| Relative filtration completion | 437 | 2 | 385 | 0 |
| Deterministic restart | 560 | 3 | 502 | 0 |

The old entry imports still expose their historical dependencies.
The [migration guide](MIGRATION_2.0.md) gives the direct imports for new proofs.

## Deterministic knowledge interface

The registry documents 28 results. Lean validated 37 result and compatibility
names via 31 separately compiled import groups. On the fixed retrieval suite,
the index found all 13 expected results in the first five hits. The historical
catalogue lookup found 5. All 63 returned results resolved to an actual
signature and sufficient import. JSON result payloads used 14,621 UTF-8 bytes
for the index and 4,526 bytes for the baseline, which returns names only.
The two Lean proof fixtures passed. Lean and the proof audit rejected the
missing hypothesis, anonymous proof hole and explicit axiom fixtures. The
comparison uses deterministic tools and makes no measurement of model token use.

Two separate generations returned the same byte hashes for both normalized
index archives. The legacy catalogue, scope cards and architecture checks are
included in the verification command. The independent Lake client checks
the actual dependency pins before compiling a small downstream proof.

[Protocol and fixtures](../AI/Benchmarks/README.md)

## API reference

The complete doc-gen4 run generated all 2,415 project module pages and
10,119 rendered declarations. It verified the sampled historical anchors,
all 28 registry anchors, the bibliography and 15,985 distinct internal
navigation destinations from project module pages. The generation script
also resolves a short Mathlib attribution in the rendered reference to
the pinned upstream source.

The released 1.0.0 site had 1,723 project module pages. The 2.0 build targets
the exhaustive module inventory, so the two counts describe different
reference coverage. The complete local generation and checks took about
2 h 41 min while other verification and build jobs were active.

## Clean build and independent installation

The comparison uses fresh archived checkouts of `7395b5d` and `23f7efc`, with the same pinned dependency cache and historical
build targets. The candidate then restores the edited file, compiles all
configured modules and audits the resulting environment. Its Lean source
digest matches the final candidate tree. A new Lake project resolves the
candidate as a local dependency, verifies the pinned transitive revisions
and builds a downstream proof.

| Build stage | Reference elapsed | Candidate elapsed | Reference user + system CPU | Candidate user + system CPU |
| --- | ---: | ---: | ---: | ---: |
| Clean project build | 4003.41 s | 2642.26 s | 14025.27 s | 12775.27 s |
| Warm build | 4.42 s | 2.57 s | 6.79 s | 3.66 s |
| After a comment-only edit | 5.71 s | 2.71 s | 11.28 s | 4.93 s |

The clean project artifacts occupied 7,890,505,313 logical bytes
across 18,400 files at the reference and 8,045,985,109
bytes across 18,872 files at the candidate.

Other local verification jobs overlapped the trials. The table therefore
reports elapsed and CPU times under load. The compiled import graph
measures the structural import reduction independently of those conditions.

[Reproduction script](../scripts/compare_library_builds.py) ·
[Independent client](../scripts/check_independent_client.py)
