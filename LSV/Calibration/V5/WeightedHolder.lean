/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.DiracScore
import LSV.Interval.PeriodicScore

/-!
# A common weighted duality estimate for smoothing and mixing
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

variable {p s : ℝ}


theorem real_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞) : Integrable f μ := by
  refine ⟨hm.aestronglyMeasurable,?_⟩
  apply lt_top_iff_ne_top.mpr
  simpa only [Real.enorm_eq_ofReal (hn _)] using hi

theorem weighted_holder {μ : Measure ℝ} {q g f : ℝ → ℝ}
    (hp : p.HolderConjugate s) (hq : Measurable q) (hq' : ∀ y, 0 < q y)
    (hg : Measurable g)
    (hf : MemLp f (ENNReal.ofReal s) (μ.withDensity (fun y => ENNReal.ofReal (q y))))
    (he : (∫⁻ y, ENNReal.ofReal (|g y|^p/q y^(p-1)) ∂μ) ≠ ∞) :
    |∫ y, g y * f y ∂μ| ≤
      (∫⁻ y, ENNReal.ofReal (|g y|^p/q y^(p-1)) ∂μ).toReal^(1/p) *
      (∫ y, q y * |f y|^s ∂μ)^(1/s) := by
  let m := μ.withDensity (fun y => ENNReal.ofReal (q y))
  let v (y : ℝ) := g y / q y
  have hv : Measurable v := hg.div hq
  have h₀ (y : ℝ) : 0 ≤ |v y|^p := rpow_nonneg (abs_nonneg _) p
  have hm : Measurable (fun y => |v y|^p) := (continuous_abs.measurable.comp hv).pow_const p
  have hh : (∫⁻ y, ENNReal.ofReal (|v y|^p) ∂m) =
      ∫⁻ y, ENNReal.ofReal (|g y|^p/q y^(p-1)) ∂μ := by
    rw [show m = μ.withDensity (fun y => ENNReal.ofReal (q y)) from rfl,lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal hm.ennreal_ofReal]
    refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (hq' y).le]
    unfold v
    rw [abs_div,abs_of_pos (hq' y),Real.div_rpow (abs_nonneg _) (hq' y).le,
      Real.rpow_sub (hq' y),Real.rpow_one,div_div_eq_mul_div]
    congr 1
    ring
  have hi := real_integrable hm h₀ (hh ▸ he : (∫⁻ y, ENNReal.ofReal (|v y|^p) ∂m) ≠ ∞)
  have hl : MemLp v (ENNReal.ofReal p) m := by
    apply (integrable_norm_rpow_iff hv.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp.pos).ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.nonneg] using hi
  have h₁ (F : ℝ → ℝ) : (∫ y, F y ∂m) = ∫ y, q y * F y ∂μ := by
    rw [integral_withDensity_ofReal _ _ hq.aemeasurable (ae_of_all _ fun y => (hq' y).le)]
  have heq : (∫ y, g y * f y ∂μ) = ∫ y, v y * f y ∂m := by
    rw [h₁]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [v]
    rw [← mul_assoc,mul_div_cancel₀ _ (hq' y).ne']
  have hu := integral_mul_norm_le_Lp_mul_Lq hp hl hf
  simp only [Real.norm_eq_abs] at hu
  rw [heq,← hh,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀),
    ENNReal.toReal_ofReal (integral_nonneg h₀),← h₁ (fun y => |f y|^s)]
  exact le_trans (by simpa only [Real.norm_eq_abs,abs_mul] using
    norm_integral_le_integral_norm (μ := m) (fun y => v y * f y)) hu

theorem mixture_holder {μ : Measure ℝ} {q g : ℝ → ℝ} (hp : 1 < p)
    (hq : Measurable q) (hq' : ∀ y, 0 < q y) (hi : Integrable q μ) (hc : 0 < ∫ y, q y ∂μ)
    (hg : Measurable g) :
    ENNReal.ofReal (|∫ y, g y ∂μ|^p / (∫ y, q y ∂μ)^(p-1)) ≤
      ∫⁻ y, ENNReal.ofReal (|g y|^p/q y^(p-1)) ∂μ := by
  let E := ∫⁻ y, ENNReal.ofReal (|g y|^p/q y^(p-1)) ∂μ
  by_cases h : E = ∞
  · exact le_top.trans_eq h.symm
  have : IsFiniteMeasure (μ.withDensity (fun y => ENNReal.ofReal (q y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hq' y).le)]
    exact ENNReal.ofReal_lt_top
  have hr := Real.HolderConjugate.conjExponent hp
  have hb := weighted_holder hr hq hq' hg (memLp_const (1:ℝ)) h
  simp only [mul_one,abs_one,Real.one_rpow] at hb
  have hu := Real.rpow_le_rpow (abs_nonneg _) hb hr.nonneg
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← rpow_mul ENNReal.toReal_nonneg,← rpow_mul hc.le,one_div_mul_cancel hr.pos.ne',
    rpow_one,one_div,mul_comm (conjExponent p)⁻¹,← div_eq_mul_inv,hr.div_conj_eq_sub_one] at hu
  exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (rpow_pos_of_pos hc _)).mpr hu)).trans_eq
    (ENNReal.ofReal_toReal h)

end
end LSV.Calibration.V5
