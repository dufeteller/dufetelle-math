# DufetelleMath 2.0.0 preparation

Work takes place on `prepare-2.0.0`. The scientific starting point is
`7395b5dcade087a4b2b0604acdfe42903c66ac52`.

| Milestone | Evidence and remaining work |
| --- | --- |
| Reference and scientific protection | The compiled inventory covers 2,344 modules and 18,457 declarations, including all 1,435 declarations in the recent strong-realization audit. The reference protects 12,193 names. The full verification command ran successfully, including the historical interface checks. See the [reference audit](docs/v2-reference-audit.md). |
| Architectural decision | The [architecture charter](ARCHITECTURE.md) and its compiled-graph check define the dependency boundary. The checker accepted the reference graph and rejected a test import from a foundation into a calibrated model. |
| Progressive migration | The [relocation manifest](verification/module-relocations.json) holds 56 moves with compatible old imports. The first 23 files moved byte for byte in `9c49211`. The later pass separated Brownian infrastructure from calibrated-model imports and replaced numbered import paths with descriptive ones. It matched 8,654 historical declaration types and 1,627 historical modules. |
| Compiled candidate surface | The combined environment contains 2,415 modules and 18,469 selected declarations. The reference contract still matches 12,193 names, including all 1,435 recent strong-realization and uniqueness declarations. The audit also checks 115 overlapping occurrences for 52 names. Only standard Lean axioms were found. |
| Scientific hierarchy | The [registry](science/registry.json) records 28 stable results. Verified 37 declarations and aliases using 31 isolated imports. The catalogue is generated from the same registry. |
| Knowledge interface | The [offline lookup](AI/README.md) provides the compiled data and file proof checks. The fixed retrieval suite recovered 13 of 13 results at five, versus 5 for lookup against the historical declaration catalogue. Two client-style proof fixtures compiled and three invalid proof fixtures were rejected. |
| Compatibility and knowledge verification | The complete verification checks passed. The older CSV graph needed the relocated owner prefix, and only its affected scope and dependent checks were rerun. Two independent compilations generated the same knowledge manifest and normalized artifact digests. |
| Documentation and independent checks | The independent Lake client installed the candidate dependency and compiled a client proof. Doc-gen4 generated all 2,415 project pages, and the documentation check passed with 15,985 distinct internal navigation destinations. The clean archived build passed, with all 2,415 modules audited and a second independent Lake client compiled. |
| Canonical declaration names | The [rename manifest](verification/declaration-renames.json) records 21 renamed statements and the removed spellings. The audit matched their statements, axioms and proof dependencies after name translation. The complete inventory covers 18,460 declarations across 2,415 modules after the nine catalogue aliases were removed. All 28 scientific IDs and the historical declaration checks passed. Doc-gen4 regenerated the local API reference and confirmed the retired names are absent. |

The local candidate satisfies the compilation, compatibility, documentation and reproducibility checks. The [audit and comparison](docs/V2_AUDIT.md) records the qualification.

Nonlinear uniqueness on the whole state space remains an open problem.
The comparisons in the library apply in their certified classes.
