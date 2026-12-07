# Measure theory

The library uses Mathlib measures, product measures, probability kernels
and Bochner or extended nonnegative integrals. Establish fibre statements
with the correct product measure before selecting a jointly measurable field.

- `DufetelleMath.MeasureTheory.weighted_products_L1` from
  `Foundations.MeasureTheory.WeightedProducts` handles strong convergence
  of unbounded weighted products under an integral moment bound.
- `DufetelleMath.MeasureTheory.density_root_strong_convergence` from
  `Foundations.MeasureTheory.DensityRoots` treats all root exponents
  without changing the selected sequence.
- `DufetelleMath.Probability.completed_conditional_moment_calibration` from
  `Foundations.MeasureTheory.BorelCompletedCalibration` gives exact
  nonnegative quotient integrability and fibre mass under positive weights
  on the original density support.

[Generic examples](../../Examples/ReusableResults.lean) ·
[Weak construction](../Recipes/WeakConstruction.md)
