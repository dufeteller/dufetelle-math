/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A standard real Brownian motion relative to a specified filtration on
the finite interval [0,T]. Independence is from the whole past sigma-algebra.
The definition makes no assertion about a continuation beyond T. -/
structure FiniteHorizonBrownian {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (hT : 0≤T) (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) T → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted ℱ W
  continuous_ae : ∀ᵐ ω ∂μ,Continuous (fun t => W t ω)
  zero_ae : W ⟨0,⟨le_rfl,hT⟩⟩=ᵐ[μ] (fun _ => 0)
  increment_law : ∀ s t : Icc (0:ℝ) T, ∀ hst : s≤t,
    HasLaw (fun ω => W t ω-W s ω) (gaussianReal 0 ⟨t.1-s.1,sub_nonneg.mpr hst⟩) μ
  increment_indep : ∀ s t : Icc (0:ℝ) T, s≤t →
    Indep (ℱ s) (MeasurableSpace.comap (fun ω => W t ω-W s ω)
      (inferInstance : MeasurableSpace ℝ)) μ

/-- Each one-time marginal has the usual centered normal law with variance t. -/
theorem FiniteHorizonBrownian.hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} {hT : 0≤T} {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (t : Icc (0:ℝ) T) : HasLaw (W t) (gaussianReal 0 ⟨t.1,t.2.1⟩) μ := by
  have hi := hW.increment_law ⟨0,⟨le_rfl,hT⟩⟩ t t.2.1
  simp only [sub_zero] at hi
  apply hi.congr
  filter_upwards [hW.zero_ae] with ω hω
  simp [hω]

end
end LSV
