# Stochastic calculus

Use finite-horizon Brownian motion, stochastic integrals with their clock
and brackets, and stopped path comparisons. Brownian martingale identities,
the deterministic restart of its filtration and its Gaussian
characterization have application-independent imports.

The calculus surface supplies `LSV.FiniteHorizonBrownian.square_martingale`
and `DufetelleMath.StochasticCalculus.brownian_restart` through the focused modules
`DufetelleMath.StochasticCalculus.BrownianMartingales` and
`DufetelleMath.StochasticCalculus.DeterministicRestart`.
The local unit-clock Itô certificate's deterministic restart lives in
`LSV.StrongExistence.LocalItoRestart`. Its certificate includes the
localized martingale and clock information used by the proof.

[Restarted Brownian displacement](../../Examples/DisciplinaryProbability.lean) ·
[Localization and transport](../Recipes/LocalizationAndTransport.md)
