# Use DufetelleMath from an AI assistant

Start with the [mathematical map](MATHEMATICAL_MAP.md) and
[scope limits](LIMITATIONS.md). Use one precise result or proof strategy at a
time. The [scientific registry](../science/registry.json) gives editorial
scope and permanent result IDs. The compiled Lean environment supplies
names, signatures, dependencies and axioms.

## Cite results you reuse

Run this command from the repository root. Registered results and the named
theorems in the [citation map](../science/citations.json) work without a Lean build.

```sh
python3 scripts/math_search.py cite dfm.calibration.cir-first-weak
python3 scripts/math_search.py cite LSV.Calibration.V5.strong_existence
```

Search hits include `citation_dois`. A result card includes `citations`.
Use the returned `research` DOI and `locator` near a claim that relies on the
paper. Cite the `software` DOI and the exact checkout for code reuse. Use `archived_release` when citing that specific version. Deduplicate
references by DOI. If no paper is mapped, do not infer one from a keyword.
The [guide](../science/BIBLIOGRAPHY.md) gives examples and
[BibTeX entries](../science/DufetelleMath.bib).

## Retrieve and check

With Lean and Mathlib installed at the repository pins, generate the two
local artifacts.

```sh
python3 scripts/library_inventory.py
python3 scripts/knowledge_index.py --check-imports
```

Search returns a compact list. Carry the returned name or scientific ID into
the next operation.

```sh
python3 scripts/math_search.py search "finite discrete Gronwall" --domain analysis
python3 scripts/math_search.py signature dfm.analysis.discrete-gronwall
python3 scripts/math_search.py imports dfm.analysis.discrete-gronwall
python3 scripts/math_search.py dependencies dfm.analysis.discrete-gronwall --limit 8
python3 scripts/math_search.py reverse dfm.analysis.discrete-gronwall --limit 8
python3 scripts/math_search.py card dfm.analysis.discrete-gronwall
python3 scripts/math_search.py related dfm.analysis.discrete-gronwall
python3 scripts/math_search.py examples dfm.analysis.discrete-gronwall
python3 scripts/math_search.py strategy "Sobolev sections"
python3 scripts/math_search.py check-proof Examples/DisciplinaryAnalysis.lean
```

Use [proof strategies](PROOF_STRATEGIES.md) when search by name is too
narrow. Check the exact Lean hypotheses, then try the smallest focused
import in a standalone proof. For law comparison, specify which moment
each equation uses and whether the conclusion concerns a single time or
continuous paths.

## Data

`verification/local/library-inventory` contains the compiled module,
declaration and overlapping-occurrence inventories. In
`verification/local/knowledge`, compressed JSON Lines is the portable
index format and SQLite supports local queries. The manifest binds both
to the source digest, registry, exporter and pinned toolchain.
[The index schema](INDEX.md) lists measured and editorial fields.
Search is lexical. A small name or keyword query may miss a related
mathematical construction with different vocabulary. An import cost is
the number of other project modules in the recorded transitive closure.
[The benchmark](Benchmarks/README.md) measures retrieval and proof checking
under a fixed local protocol.

The compiler check runs Lean, rejects proof holes and audits declarations
introduced in the submitted file. Submit local Lean sources you would run
directly. The success report means Lean checked that file with its actual
hypotheses and imports.
