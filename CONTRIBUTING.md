# Contributing

Thank you for helping maintain DufetelleMath. The project formalizes research
mathematics; contributions should preserve the exact hypotheses, objects, and
conclusions represented by the Lean statements.

## Reproduce the current checks

Install Git, Python 3.11 or later, and `elan`. The toolchain and dependency commits are
pinned in `lean-toolchain`, `MATHLIB_REV`, and `lake-manifest.json`.

```sh
./scripts/bootstrap.sh
lake exe cache get
./scripts/verify.sh
```

The verification script builds every configured library module, including
compatibility modules outside the umbrella imports. Lean inventories the
compiled declarations, checks their transitive axioms, and compares public
types, definitions, and selected interface attributes to the protected
reference. The script also runs the historical checks and validates local
Markdown links. It writes generated data and logs to `verification/local/`.

To run the compiled library audit on its own, use
`python3 scripts/library_inventory.py`.


## Mathematical changes

- State precisely which theorem hypotheses or conclusions a change affects.
- Do not weaken conclusions, add redundant or conclusion-equivalent premises,
  or alter the modeled stochastic objects merely to make a proof compile.
- Do not add `sorry`, `admit`, `sorryAx`, or nonstandard axioms.
- Preserve public names and imports when moving declarations; add compatibility
  modules when a public path must change.
- Update the scientific catalogue and the relevant module introduction when a
  public result changes. Describe the exact formal scope and any remaining gap.
- Run the axiom and signature audits for the affected public results in addition
  to the project verification command.

Compilation establishes kernel acceptance of the coded statement and proof.
It does not, by itself, establish correspondence with an informal theorem or a
research manuscript; substantive mathematical changes need a written argument
for that correspondence.

## Architecture and dependencies

Use the source dependency graph and real mathematical interfaces when splitting
modules. Keep generic measure, probability, functional-analysis, and
martingale results independent of the LSV application whenever their actual
dependencies permit it. Do not add an upstream dependency or submit external
contributions without authorization from the project maintainer.

Third-party files retain their original license and provenance notices. Do not
copy external material without verifying its attribution and license.
