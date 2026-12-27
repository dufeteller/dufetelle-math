/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

/-!
# DufetelleMath guide

The [calibrated weak-existence theorems](LSV/MainTheorems/CalibratedWeakExistence.html)
cover general and deterministic initial laws under the G0 coefficient
hypotheses. The asserted density positivity, calibration and drivers refer to
the same constructed law.

The [Heston theorem](LSV/MainTheorems/HestonCalibratedWeakExistence.html)
treats a CIR factor. The [positive-factor theorem](LSV/MainTheorems/PositiveFactorCalibratedWeakExistence.html)
treats the coefficients of (P1)–(P4), including state-dependent correlation.
Its [solution interface](LSV/PositiveFactor/Model/WeakSolution.html) gives the
stochastic equations in physical coordinates.

## Mathematical entry points

- [Analysis](Foundations/Analysis.html) groups time comparison, entropy and weak calculus.
- [Measure theory](Foundations/MeasureTheory.html) groups convergence, conditioning and duality.
- [Probability](Foundations/Probability.html) groups martingales, tightness and probability curves.
- [Whole-space regularity](LSV/Analysis/WholeSpaceRegularity.html) gives estimates on the constructed density roots.
- [Conditioning and calibrated flux](LSV/Calibration/ConditioningAndFlux.html) identifies the model's quotient.
- [Scalar target diffusion](LSV/Scalar/TargetDiffusion.html) gives strong existence, uniqueness and law identification for the scalar equation.
- [Periodic weak existence](LSV/Periodic/WeakExistence.html) gives a limiting law with the prescribed marginal.
- [Entropy and compactness](LSV/Time/EntropyAndCompactness.html) groups estimates used in the time evolution.

## Checked examples

[Reusable theorems](Examples/ReusableResults.html),
[periodic probability curve](Examples/PeriodicCurve.html),
[constant coefficients](Examples/ConstantCoefficients.html), and
[nonconstant local variance](Examples/VariableLocalVariance.html).
-/
