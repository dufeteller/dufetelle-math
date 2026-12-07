# Probability

The probability layer treats continuous path spaces, finite-horizon
Brownian records, conditional laws, coupling, moment estimates and
filtration completion. When two constructions preserve the same
coordinate law, identify the joint law with the inputs before
transporting a conditional statement.

- `DufetelleMath.Probability.continuous_path_tightness_of_fourth_moment` from
  `Foundations.Probability.ContinuousPathTightness` controls path-space
  tightness.
- `LSV.FiniteHorizonBrownian.hasLaw` from
  `DufetelleMath.Probability.FiniteHorizonBrownian` gives Gaussian
  one-time laws from increments and the initial value.
- `LSV.FiniteHorizonBrownian.relativeCompleted_core` from
  `DufetelleMath.Probability.BrownianFiltrationCompletion` preserves
  Brownian motion in the specified relative completion.

[Brownian moment example](../../Examples/DisciplinaryProbability.lean) ·
[Coupling guide](../Recipes/Realization.md)
