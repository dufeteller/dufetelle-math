# Analysis

The reusable modules work with scalar sections, weak directional
derivatives, absolutely continuous primitives, density roots and Hilbert
space approximations. Start from the measure and interval of the goal.
Keep the same almost-everywhere representative when taking a derivative
and a weighted norm.

- For absolute continuity of a composition use `DufetelleMath.Analysis.absolutelyContinuous_exp`
  from `Foundations.Analysis.AbsolutelyContinuousExp`.
- For measurable representatives and mixed limits use
  `DufetelleMath.Analysis.mixed_sobolev_primitive_closure` from
  `Foundations.Analysis.MixedSobolevPrimitiveClosure`.
- For a finite recurrence use `DufetelleMath.Analysis.finite_discrete_gronwall_exp` from
  `Foundations.Analysis.DiscreteGronwall`.

[Worked recurrence](../../Examples/DisciplinaryAnalysis.lean) ·
[Sobolev strategy](../Recipes/SobolevClosure.md)
