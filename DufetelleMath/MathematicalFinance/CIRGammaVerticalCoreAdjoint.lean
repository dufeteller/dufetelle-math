/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy

/-! Weighted vertical integration by parts on a stationary CIR fibre. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The locally bounded CIR generator acting on a smooth test is the
adjoint of its weighted gradient against a smooth core density. The
test can be nonzero at the degenerate edge. -/
theorem integral_cirGammaVerticalGenerator_eq_coreGradient {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (huC : HasCompactSupport u) (huSupp : tsupport u ⊆ Ioi 0)
    (hv : ContDiff ℝ ∞ v) :
    let γ := gammaMeasure ν rate
    (∫ y, u y*((ν-rate*y)*deriv v y+y*deriv (deriv v) y) ∂γ) =
      -(∫ y, (Real.sqrt y*deriv u y)*(Real.sqrt y*deriv v y) ∂γ) := by
  intro γ
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let g := deriv v
  have hg : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.mp hv).2
  let f (y : ℝ) := u y*g y
  have hf : ContDiff ℝ ∞ f := hu.mul hg
  have hfC : HasCompactSupport f := huC.mul_right
  have hfSupp : tsupport f ⊆ Ioi 0 := tsupport_mul_subset_left.trans huSupp
  have hγ := integral_gamma_verticalMoment_eq hν hr f hf hfC hfSupp
  let A (y : ℝ) := y*deriv u y*g y
  let B (y : ℝ) := y*u y*deriv g y
  let C (y : ℝ) := (ν-rate*y)*f y
  let M (y : ℝ) := (rate*y/ν)*f y
  have hD (y : ℝ) : deriv f y = deriv u y*g y+u y*deriv g y :=
    (((hu.differentiable (by simp) y).hasDerivAt).fun_mul ((hg.differentiable (by simp) y).hasDerivAt)).deriv
  have hA : Integrable A γ := by
    have hc : Continuous A := (continuous_id.mul (contDiff_infty_iff_deriv.mp hu).2.continuous).mul hg.continuous
    exact hc.integrable_of_hasCompactSupport ((huC.deriv.mul_left (f := fun y => y)).mul_right)
  have hB : Integrable B γ := by
    have hc : Continuous B := (continuous_id.mul hu.continuous).mul (contDiff_infty_iff_deriv.mp hg).2.continuous
    exact hc.integrable_of_hasCompactSupport ((huC.mul_left (f := fun y => y)).mul_right)
  have hC : Integrable C γ := by
    have hc : Continuous C := (continuous_const.sub (continuous_const.mul continuous_id)).mul hf.continuous
    exact hc.integrable_of_hasCompactSupport hfC.mul_left
  have hM : Integrable M γ := by
    have hc : Continuous (fun y : ℝ => rate*y/ν) := by fun_prop
    exact (hc.mul hf.continuous).integrable_of_hasCompactSupport hfC.mul_left
  have hfI : Integrable f γ := hf.continuous.integrable_of_hasCompactSupport hfC
  have h₁ : (∫ y, y*deriv f y ∂γ) = (∫ y, A y ∂γ)+(∫ y, B y ∂γ) := by
    rw [← integral_add hA hB]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [hD]
    dsimp only [A,B]
    ring
  have h₂ : (∫ y, C y ∂γ) = ν*((∫ y, f y ∂γ)-(∫ y, M y ∂γ)) := by
    rw [← integral_sub hfI hM,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [C,M,Pi.sub_apply]
    field_simp [hν.ne']
  have hEq : (∫ y, A y ∂γ)+(∫ y, B y ∂γ)+(∫ y, C y ∂γ) = 0 := by
    rw [h₂,← h₁,hγ]
    dsimp only [M]
    ring
  have h₃ : (∫ y, u y*((ν-rate*y)*deriv v y+y*deriv (deriv v) y) ∂γ) =
      (∫ y, B y ∂γ)+(∫ y, C y ∂γ) := by
    rw [← integral_add hB hC]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [B,C,f,g]
    ring
  have h₄ : (∫ y, (Real.sqrt y*deriv u y)*(Real.sqrt y*deriv v y) ∂γ) = ∫ y, A y ∂γ := by
    apply integral_congr_ae
    filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
    dsimp only [A,g]
    calc
      _ = Real.sqrt y*Real.sqrt y*deriv u y*deriv v y := by ring
      _ = _ := by rw [Real.mul_self_sqrt hy]
  rw [h₃,h₄]
  linarith only [hEq]

end DufetelleMath.MathematicalFinance
