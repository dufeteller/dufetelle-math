# DufetelleMath 2.5.0

This version integrates a selected set of results from Recalibration LSV V13
on the 2.4.0 baseline.

## Scientific content

- 580 added curated catalogue entries: 572 theorems and 8 definitions;
  774 entries in total, preserving the previous 194.
- Common Lean import: `DufetelleMath.MathematicalFinance.RecalibrationV13`.
  The [section-by-section inventory](RECALIBRATION_V13_RESULTS.tsv) gives
  exact public names and declaring modules for the selection.
- [Scope and hypotheses](RECALIBRATION_V13.md) include the two-weight linear
  inverse, local fixed point and calibrated diffusion branches at §19.1.
  The stationary and compensated Gaussian references have different hypotheses
  and time horizons. Frozen-coefficient law uniqueness is not unrestricted nonlinear uniqueness.

The 580 entries include auxiliary results; they do not represent 580 numbered
paper theorems or a complete formalization of V13.

## Verification provenance

[CI run 20](https://github.com/dufeteller/dufetelle-math/actions/runs/52228832619)
completed successfully on 28 December 2026 for PR #5, source head
`9f4469e9c1d2f1ac53cad33595ac02a8e7732d4b`, merge checkout
`3e7f1d5b6dbc69aae4d9603641e76970da91be86`.
The six compilation batches (6,190 configured modules), full verification
script, V13 manifest and axiom checks, historical public interface checks,
declaration inventory and independent Git installation all passed. The
new metadata revision is checked separately; see its own CI status.

Lean and Mathlib remain pinned to the same versions. The existing public
identifiers, historic imports and third-party licence notices are preserved.

## Citation

For this version cite the published Git tag or exact commit. The prior 2.4.0
DOI identifies only the earlier archive; the [concept DOI](https://doi.org/10.5281/zenodo.24694795)
identifies the project as a whole. A version-specific DOI will be recorded
when available.
