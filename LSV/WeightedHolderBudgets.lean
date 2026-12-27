/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ConditionalCalibratedRatioMoments
import Foundations.MeasureTheory.PowerIntegrability

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem weightedDensity_integrable_iff (q f : Ω → ℝ) (hq : AEMeasurable q μ)
    (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x) :
    Integrable f (μ.withDensity (fun x => ENNReal.ofReal (q x))) ↔ Integrable (fun x => q x*f x) μ := by
  have hh := integrable_withDensity_iff_integrable_smul₀' hq.ennreal_ofReal
    (ae_of_all μ (fun x => ENNReal.ofReal_lt_top)) (g := f)
  refine hh.trans (integrable_congr ?_)
  filter_upwards [hq0] with x hx
  simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]

/-- Weighted Holder with the EXACT conjugate exponents from the scalar
budget. All Lp and product integrability are derived from weighted powers. -/
theorem weighted_holder_integral_bound (q f h : Ω → ℝ) (A B : ℝ) (hAB : A.HolderConjugate B)
    (hq : Measurable q) (hf : Measurable f) (hh : Measurable h)
    (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hif : Integrable (fun x => q x*(f x)^A) μ)
    (hih : Integrable (fun x => q x*(h x)^B) μ) :
    Integrable (fun x => q x*(f x*h x)) μ ∧
    (∫ x, q x*(f x*h x) ∂μ) ≤
      (∫ x, q x*(f x)^A ∂μ)^(1/A)*(∫ x, q x*(h x)^B ∂μ)^(1/B) := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (q x))
  have hiF : Integrable (fun x => (f x)^A) ν := (weightedDensity_integrable_iff q _ hq.aemeasurable hq0).mpr hif
  have hiH : Integrable (fun x => (h x)^B) ν := (weightedDensity_integrable_iff q _ hq.aemeasurable hq0).mpr hih
  have hAC := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (q x))
  have hfν : ∀ᵐ x ∂ν, 0 ≤ f x := hAC.ae_le hf0
  have hhν : ∀ᵐ x ∂ν, 0 ≤ h x := hAC.ae_le hh0
  have hLpF := nonnegative_memLp_of_power f A hAB.pos hf.aestronglyMeasurable hfν hiF
  have hLpH := nonnegative_memLp_of_power h B hAB.symm.pos hh.aestronglyMeasurable hhν hiH
  have hiProd : Integrable (fun x => f x*h x) ν := by
    apply ((hiF.div_const A).add (hiH.div_const B)).mono' (hf.mul hh).aestronglyMeasurable
    filter_upwards [hfν,hhν] with x hfx hhx
    change ‖f x*h x‖ ≤ (f x)^A/A+(h x)^B/B
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hfx hhx)]
    exact Real.young_inequality_of_nonneg hfx hhx hAB
  have hbound := integral_mul_le_Lp_mul_Lq_of_nonneg hAB hfν hhν hLpF hLpH
  refine ⟨(weightedDensity_integrable_iff q _ hq.aemeasurable hq0).mp hiProd,?_⟩
  have heF := integral_withDensity_ofReal μ q hq.aemeasurable hq0 (fun x => (f x)^A)
  have heH := integral_withDensity_ofReal μ q hq.aemeasurable hq0 (fun x => (h x)^B)
  have heP := integral_withDensity_ofReal μ q hq.aemeasurable hq0 (fun x => f x*h x)
  rw [heF,heH,heP] at hbound
  exact hbound
end
end LSV
