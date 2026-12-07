# Periodic entropy, weak–strong comparison and path laws

Use this route in a periodic calibrated model with a positive classical
comparator. Establish the initial trace and compare the price marginals
through the scalar forward equation.

- In an approximation proof, use the same Fourier limit for the
  densities and signed weak derivative fields. Identify the square-root
  derivatives on the correct positivity set and retain the correlated
  cross term in the quadratic entropy production. Time-test the
  inequality on the closed interval, retaining the initial term.
- In the energy class, derive the negative Sobolev time derivative and
  the weak chain and energy identities from the actual currents.
  The density and its own conditional moment then give the entropy
  admissibility bound when the stated moment product or fibre budget holds.
- In a comparison, use the weak entropy inequality and the classical
  test functions to control the centered relative entropy. Conditional
  Pinsker bounds the conditional moment error. Keep the positive classical
  comparison density and time boundary data in the coefficients of the
  estimate. Gronwall gives equality with a common initial density.
- To pass from one-time laws to path laws, construct the stochastic
  comparator on the torus, identify the shared occupation law and
  moments, then apply transport and fixed-moment path-law uniqueness
  with the required stochastic certificates.

Use `dfm.pde.fourier-entropy-admissibility`,
`dfm.pde.energy-class-entropy`,
`dfm.pde.periodic-weak-strong-uniqueness`, and
`dfm.calibration.periodic-path-law-uniqueness`. The hypotheses differ
from the weak energy comparison based on small oscillation.

[Periodic example](../../Examples/PeriodicCurve.lean) ·
[Scope and limits](../LIMITATIONS.md)
