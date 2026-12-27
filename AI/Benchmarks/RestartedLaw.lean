/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.StochasticCalculus.DeterministicRestart

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

example {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {μ : Measure Ω}
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) T → Ω → ℝ}
    (hW : LSV.FiniteHorizonBrownian T (hr.trans hrT) μ ℱ W)
    (t : Icc (0 : ℝ) (T - r)) :
    HasLaw (LSV.restartDisplacement hr hrT W t) (gaussianReal 0 ⟨t.1, t.2.1⟩) μ :=
  (DufetelleMath.StochasticCalculus.brownian_restart hr hrT hW).hasLaw t
