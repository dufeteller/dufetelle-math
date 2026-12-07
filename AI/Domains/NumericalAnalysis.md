# Numerical analysis

The repository includes planar covariance factorization, time partitions,
quadrature, Euler and Fourier approximations, and convergence for coupled
scalar solutions of smooth coefficient approximations. Inspect the error
variable and time norm before selecting a result.

- `DufetelleMath.NumericalAnalysis.PlanarCholesky` treats positive
  two-dimensional covariance matrices.
- `Foundations.Analysis.UniformIntervalSubdivision` supplies deterministic
  mesh control.
- `LSV.ScalarApproximationStability` controls the expected squared path
  supremum under a common Brownian input, smooth coefficient approximations
  and converging initial differences in L².
- `LSV.Periodic.Entropy.FourierAdmissibility` handles the selected periodic
  Fourier limits under the theorem's admissibility budgets.

[Weak construction](../Recipes/WeakConstruction.md) ·
[Fourier and entropy route](../Recipes/PeriodicEntropy.md)
