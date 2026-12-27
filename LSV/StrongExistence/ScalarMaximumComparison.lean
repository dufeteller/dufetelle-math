/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The order argument in the scalar maximum approach to uniqueness. -/

open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

namespace LSV

/-- Ordered real variables with the same law agree almost surely. The
bounded strictly increasing test avoids any assumption on their moments. -/
theorem ae_eq_of_ordered_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hLaw : IdentDistrib X Y μ μ) (hXY : ∀ᵐ w ∂μ, X w ≤ Y w) :
    X =ᵐ[μ] Y := by
  let f := Real.arctan
  have hf := Real.continuous_arctan.measurable
  have hB (x : ℝ) : ‖f x‖ ≤ Real.pi / 2 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le,(Real.arctan_lt_pi_div_two x).le⟩
  have hX : Integrable (f ∘ X) μ :=
    (integrable_const (Real.pi / 2)).mono' (hf.comp_aemeasurable hLaw.aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ (fun ω => hB (X ω)))
  have hY : Integrable (f ∘ Y) μ :=
    (integrable_const (Real.pi / 2)).mono' (hf.comp_aemeasurable hLaw.aemeasurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun ω => hB (Y ω)))
  have hi := (hLaw.comp hf).integral_eq
  have hn : ∀ᵐ ω ∂μ, 0 ≤ (f ∘ Y) ω - (f ∘ X) ω :=
    hXY.mono (fun _ h => sub_nonneg.mpr (Real.arctan_mono h))
  have hz : (∫ ω, (f ∘ Y) ω - (f ∘ X) ω ∂μ) = 0 := by
    rw [integral_sub hY hX, hi, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae hn (hY.sub hX)).mp hz).mono
    (fun _ hz => Real.arctan_injective (sub_eq_zero.mp hz).symm)

/-- If two scalar solutions and their pointwise maximum have the same
time marginals, their continuous sample paths are indistinguishable.
The stochastic step in this method is the maximum equation. -/
theorem continuous_paths_ae_eq_of_maximum_marginals
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : ℝ} (X Y : Ω → C(Icc (0 : ℝ) T, ℝ))
    (hX : ∀ t, IdentDistrib (fun ω => X ω t) (fun ω => max (X ω t) (Y ω t)) μ μ)
    (hY : ∀ t, IdentDistrib (fun ω => Y ω t) (fun ω => max (X ω t) (Y ω t)) μ μ) :
    X =ᵐ[μ] Y := by
  have hz (t : Icc (0 : ℝ) T) : ∀ᵐ ω ∂μ, X ω t = Y ω t := by
    have h₁ := ae_eq_of_ordered_identDistrib μ _ _ (hX t) (ae_of_all _ (fun _ => le_max_left _ _))
    have h₂ := ae_eq_of_ordered_identDistrib μ _ _ (hY t) (ae_of_all _ (fun _ => le_max_right _ _))
    filter_upwards [h₁,h₂] with ω hx hy
    exact hx.trans hy.symm
  obtain ⟨S,hS,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let : Countable S := hS.to_subtype
  filter_upwards [ae_all_iff.2 (fun t : S => hz t.val)] with ω hw
  apply ContinuousMap.ext
  intro t
  exact (show EqOn (X ω) (Y ω) S from fun s hs => hw ⟨s,hs⟩).closure
    (X ω).continuous (Y ω).continuous (hSd t)

end LSV
