/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GammaPowerMoments

/-! Initial gamma moments for positive-factor boundary tests. -/

open MeasureTheory ProbabilityTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A strict generator margin admits an inverse-power exponent which is
also integrable under the original gamma trace. -/
theorem exists_cirBoundary_inversePower_with_gammaMoment {ν rate A v : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (hv : 0 ≤ v) (hF : v < 2*A) :
    ∃ p : ℝ, 0 < p ∧ p < ν ∧ (p+1)*v < 2*A ∧
      Integrable (fun y : ℝ => y^(-p)) (gammaMeasure ν rate) := by
  let δ := 2*A-v
  let p := min (ν/2) (δ/(2*(1+v)))
  have hδ : 0 < δ := sub_pos.mpr hF
  have hDen : 0 < 2*(1+v) := by positivity
  have hp : 0 < p := lt_min (by positivity) (div_pos hδ hDen)
  have hpν : p < ν := (min_le_left _ _).trans_lt (by linarith)
  have hPV : p*(2*(1+v)) ≤ δ := (le_div_iff₀ hDen).mp (min_le_right _ _)
  have hV : 2*(p*v) ≤ δ := by nlinarith only [hPV,hp]
  refine ⟨p,hp,hpν,?_,?_⟩
  · have hδ' : δ = 2*A-v := rfl
    nlinarith only [hV,hδ,hδ']
  · exact DufetelleMath.Probability.integrable_gammaMeasure_rpow hν hr (by linarith)

/-- The undiscounted linear Lyapunov test has the exact gamma initial mean. -/
theorem integral_cirInitialLinearLyapunov {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) :
    (∫ y : ℝ, 1+y ∂gammaMeasure ν rate) = 1+ν/rate := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  have hMoment : Integrable (fun y : ℝ => y) (gammaMeasure ν rate) := by
    simpa only [Real.rpow_one] using
      DufetelleMath.Probability.integrable_gammaMeasure_rpow hν hr (t := 1) (by linarith)
  rw [integral_add (integrable_const 1) hMoment]
  have h := DufetelleMath.Probability.integral_gammaMeasure_rpow hν hr (t := 1) (by linarith)
  rw [Real.Gamma_add_one hν.ne', Real.rpow_one] at h
  have h' : (∫ y : ℝ, y ∂gammaMeasure ν rate) = ν/rate := by
    calc
      _ = (ν*Real.Gamma ν)/(Real.Gamma ν*rate) := by simpa only [Real.rpow_one] using h
      _ = ν/rate := by field_simp [Real.Gamma_pos_of_pos hν |>.ne', hr.ne']
  simp [h']

end DufetelleMath.MathematicalFinance
