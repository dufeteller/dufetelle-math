/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarSmoothing

/-!
# Two obstructions following Remark 2
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open ProbabilityTheory

/-- All variance ratios can be one while the physical mean is infinite,
even against a nondegenerate Gaussian with arbitrary mean. -/
theorem quartic_scale (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    ¬ Integrable (fun x : ℝ => exp (x^4)) (gaussianReal m v) := by
  intro hi
  rw [gaussianReal_of_var_ne_zero _ hv.ne'] at hi
  have hh := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m v)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hi
  simp only [toReal_gaussianPDF,smul_eq_mul] at hh
  have hv' : 0 < (v:ℝ) := hv
  let R := |m| + √(2/(v:ℝ))
  let C := (√(2*π*(v:ℝ)))⁻¹
  have hc : 0 < C := by unfold C; positivity
  have he : IntegrableOn (fun _ => C) (Ioi R) volume := by
    refine hh.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu : |m| + √(2/(v:ℝ)) < x := hx
    have h1 : (x-m)^2 ≤ 4*x^2 := by
      have ha : |m| < x := by linarith [sqrt_nonneg (2/(v:ℝ))]
      nlinarith [abs_le.mp ha.le]
    have h2 : 2/(v:ℝ) ≤ x^2 :=
      (Real.sqrt_le_iff.mp (by linarith [abs_nonneg m] : √(2/(v:ℝ)) ≤ x)).2
    have h3 : 0 ≤ -(x-m)^2/(2*(v:ℝ))+x^4 := by
      rw [neg_div,add_comm,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hv').mp h2) (sq_nonneg x)]
    rw [Real.norm_eq_abs,abs_of_pos hc,gaussianPDFReal,mul_assoc,← exp_add]
    simpa only [one_div,mul_one] using mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr h3) hc.le
  rw [integrableOn_const_iff] at he
  simp [hc.ne'] at he

/-- Perfect correlation forces the occupation onto the graph y=x+t/2
when the two coordinates use the same noise with unit coefficients. -/
theorem graph_singular (ν : Measure ((ℝ × ℝ) × ℝ)) (hν : ν ≠ 0)
    (h : ∀ᵐ w ∂ν, w.2 = w.1.2 + w.1.1/2) : ¬ ν ≪ volume := by
  let E := {w : (ℝ × ℝ) × ℝ | w.2 = w.1.2 + w.1.1/2}
  have hm : MeasurableSet E := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have he : volume E = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hm]
    have hp (z : ℝ × ℝ) : Prod.mk z ⁻¹' E = {z.2+z.1/2} := rfl
    simp [hp]
  intro ha
  have hz : ν E = 0 := ha he
  have hf : ν Eᶜ = 0 := h
  apply hν
  apply Measure.measure_univ_eq_zero.mp
  rw [← union_compl_self E]
  exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hz,hf,add_zero]))


end
end LSV.Calibration.V5
