/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyPrice
import LSV.ScalarTightnessCutoff

/-!
# Uniform tightness of the regularized price marginals from the price equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}


theorem price_cost {B₁ B₂ : ℝ} (hb₁ : 0 ≤ B₁) (hb₂ : 0 ≤ B₂)
    (hb : ∀ j x, |deriv (scalarTightnessCutoff j) x| ≤ B₁/((j:ℝ)+1) ∧
      |deriv (deriv (scalarTightnessCutoff j)) x| ≤ B₂/((j:ℝ)+1)^2)
    (j n : ℕ) (ht : t ∈ Icc 0 D.T) :
    |(∫ x, scalarTightnessCutoff j x ∂(F.Q n t : Measure ℝ))-
      (∫ x, scalarTightnessCutoff j x ∂(μ.map Prod.fst : Measure ℝ))| ≤
      scalarCutoffTimeCost D.H.hi D.T B₁ B₂ j := by
  let f : ℝ → ℝ := scalarTightnessCutoff j
  have he := (F.equation n).2 f (coefficientFactorCutoff j).contDiff
    (coefficientFactorCutoff j).hasCompactSupport t ht
  rw [show F.Q n 0 = μ.map Prod.fst from F.same_law n] at he
  let K := D.H.hi/2*(B₂/((j:ℝ)+1)^2+B₁/((j:ℝ)+1))
  have hu := D.H.hi_pos D.pos.le
  have hK : 0 ≤ K := by unfold K; positivity
  rw [he,add_sub_cancel_left,intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
  have hh : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ‖∫ x, F.a n (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(F.Q n s : Measure ℝ)‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine norm_integral_le_of_norm_le_const (C := K) ?_ |>.trans_eq (by simp)
    refine ae_of_all _ fun x => ?_
    have ha := (F.target n).bounds s ⟨hs.1.le,hs.2.trans ht.2⟩ x
    have hp := (F.target n).positive.trans_le ha.1
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ F.a n (s,x)/2),Real.norm_eq_abs]
    exact mul_le_mul (div_le_div_of_nonneg_right (ha.2.trans_eq (F.same n).2.1) (by norm_num))
      ((abs_sub _ _).trans (add_le_add (hb j x).2 (hb j x).1)) (abs_nonneg _) (by positivity)
  have hv := norm_integral_le_of_norm_le_const hh
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,sub_zero,
    max_eq_left ht.1] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left ht.2 hK)

theorem price_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ n t, t ∈ Icc 0 D.T →
      (F.Q n t : Measure ℝ) (Icc (-R) R)ᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨B₁,B₂,h₁,h₂,h⟩ := scalarTightnessCutoff_derivative_budgets
  have hi := (scalarTightnessCutoff_integral_tendsto (μ.map Prod.fst)).eventually
    (lt_mem_nhds (by linarith : 1-ε/2<1))
  have hc := (scalarCutoffTimeCost_tendsto D.H.hi D.T B₁ B₂).eventually
    (gt_mem_nhds (half_pos hε))
  obtain ⟨j,hj,hj'⟩ := (hi.and hc).exists
  refine ⟨2*((j:ℝ)+1),by positivity,?_⟩
  intro n t ht
  have hh := (abs_le.mp (F.price_cost h₁ h₂ h j n ht)).1
  apply le_trans _ ((scalarTightnessCutoff_tail (F.Q n t) j).trans (ENNReal.ofReal_le_ofReal
    (by linarith only [hj,hj',hh])))
  exact measure_mono (fun _ hx => lt_of_not_ge fun h => hx (abs_le.mp h))

end Family

end Regularization

end
end LSV.Calibration.CIR
