/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherBudget

/-!
# Strong convergence from almost everywhere convergence at fixed mass
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem equal_mass {p : ℕ → Ω → ℝ} {q : Ω → ℝ}
    (hi : ∀ n, Integrable (p n) μ) (hj : Integrable q μ)
    (hn : ∀ n, ∀ᵐ z ∂μ, 0 ≤ p n z) (hq : ∀ᵐ z ∂μ, 0 ≤ q z)
    (he : ∀ n, (∫ z, p n z ∂μ) = ∫ z, q z ∂μ)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => p n z) atTop (𝓝 (q z))) :
    Tendsto (fun n => ∫ z, |p n z - q z| ∂μ) atTop (𝓝 0) := by
  let f (n : ℕ) (z : Ω) := |p n z - q z| - (p n z - q z)
  have hf (n : ℕ) : Integrable (f n) μ :=
    (((hi n).sub hj).abs).sub ((hi n).sub hj)
  have hl := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => (0:ℝ))
    (fun z => 2*q z) (fun n => (hf n).aestronglyMeasurable) (hj.const_mul _) (by
      intro n
      filter_upwards [hn n,hq] with z hz h
      unfold f; rw [Real.norm_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
      cases le_total (p n z) (q z) with
      | inl hh => rw [abs_of_nonpos (sub_nonpos.mpr hh)]; linarith
      | inr hh => rw [abs_of_nonneg (sub_nonneg.mpr hh)]; linarith) (by
      filter_upwards [ht] with z hz
      have hh := hz.sub_const (q z)
      simpa only [sub_self,abs_zero] using hh.abs.sub hh)
  rw [MeasureTheory.integral_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have ha : Integrable (fun z => p n z-q z) μ := (hi n).sub hj
  unfold f
  rw [integral_sub ha.abs ha,integral_sub (hi n) hj,he n,sub_self,sub_zero]

end Fisher

end
end LSV.Calibration.CIR
