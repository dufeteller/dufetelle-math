/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicHolder

/-!
# Localized integral budgets and the inverse-moment bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g u v D : Ω → ℝ}


structure Budget (μ : Measure Ω) (f : Ω → ℝ) (K : ℝ) : Prop where
  integrable : Integrable f μ
  upper : (∫ z, f z ∂μ) ≤ K

theorem Budget.add (hf : Budget μ f K) (hg : Budget μ g L) :
    Budget μ (fun z => f z+g z) (K+L) := by
  refine ⟨hf.integrable.add hg.integrable,?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.upper hg.upper

theorem Budget.scale (hf : Budget μ f K) (hc : 0 ≤ c) :
    Budget μ (fun z => c*f z) (c*K) := by
  refine ⟨hf.integrable.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.upper hc

theorem Budget.divide (hf : Budget μ f (K*L)) (hl : 0 < L) :
    Budget μ (fun z => f z/L) K := by
  refine ⟨hf.integrable.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ hl]
  exact hf.upper

theorem Budget.dominate (hf : Budget μ f K) (hm : AEStronglyMeasurable g μ)
    (hh : ∀ᵐ z ∂μ, |g z| ≤ f z) :
    Integrable g μ ∧ |∫ z, g z ∂μ| ≤ K := by
  have he : ∀ᵐ z ∂μ, ‖g z‖ ≤ f z := by simpa only [Real.norm_eq_abs]
  exact ⟨hf.integrable.mono' hm he,(norm_integral_le_of_norm_le hf.integrable he).trans hf.upper⟩

/-- On the active bin B ≤ c/L. No negative moment of the factor itself
is required. -/
theorem inverse_level {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (hp : 0 ≤ p)
    (hb : 0 < B) (h : B*L ≤ c) :
    B^p ≤ c^p*L^(-p) := by
  rw [rpow_neg hL.le,← div_eq_mul_inv,← div_rpow hc.le hL.le]
  exact rpow_le_rpow hb.le ((le_div_iff₀ hL).mpr h) hp

theorem Budget.level {E : Set Ω} (hv : Budget μ v (K*N))
    (hm : MeasurableSet E) (hp : 0 < B)
    (hh : ∀ᵐ z ∂μ, 0 ≤ v z ∧ (z ∈ E → B^p ≤ v z)) :
    Budget μ (E.indicator (fun _ => 1)) (K*(N*B^(-p))) := by
  have he : ∀ᵐ z ∂μ, |E.indicator (fun _ => (1:ℝ)) z| ≤ B^(-p)*v z := by
    filter_upwards [hh] with z hz
    by_cases h : z ∈ E
    · rw [indicator_of_mem h,abs_one,rpow_neg hp.le,inv_mul_eq_div,one_le_div (by positivity)]
      exact hz.2 h
    rw [indicator_of_notMem h,abs_zero]
    exact mul_nonneg (by positivity) hz.1
  obtain ⟨hi,hi'⟩ := (hv.scale (by positivity : 0 ≤ B^(-p))).dominate
    (measurable_const.indicator hm).aestronglyMeasurable he
  exact ⟨hi,((le_abs_self _).trans hi').trans (le_of_eq (by ring))⟩

end Dynamic

end
end LSV.Calibration.CIR
