/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Foundations.Probability.GammaHardy
import Foundations.Probability.GammaPowerMoments
import Foundations.MeasureTheory.ProductL2Mean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Stability of the inverse tilt in the gamma factor norm. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The nonnegative factor contributes only a first moment to the price of
changing the inverse tilt parameter, including at zero tilt. -/
theorem cirInverseTilt_increment_le_factor {α β y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hy : 0 ≤ y) :
    |Real.exp (-α*y/2)-Real.exp (-β*y/2)| ≤ |α-β| * (y/2) := by
  let f (z : ℝ) := Real.exp (-z*y/2)
  have hD (z : ℝ) : HasDerivAt f ((-y/2)*f z) z := by
    have H := ((hasDerivAt_id z).const_mul (-y/2)).exp
    convert H using 1
    · funext x
      exact congrArg Real.exp (by change -x*y/2 = (-y/2)*x; ring)
    · dsimp only [f]
      rw [show -y/2*(id z) = -z*y/2 by simp only [id_eq]; ring]
      ring
  have hB (z : ℝ) (hz : z ∈ Ici (0 : ℝ)) : ‖deriv f z‖ ≤ y/2 := by
    rw [(hD z).deriv,norm_mul,Real.norm_of_nonpos (by linarith : -y/2 ≤ 0),
      Real.norm_of_nonneg (Real.exp_nonneg _),neg_div,neg_neg]
    have he : f z ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hy) (by norm_num))
    exact mul_le_of_le_one_right (by positivity) he
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hD z).differentiableAt) hB hβ hα
  change |f α-f β| ≤ _
  simpa only [Real.norm_eq_abs,mul_comm] using h

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)

local notation "γ" => gammaMeasure ν rate

include hν hr in
theorem memLp_cirInverseTilt_gamma (α : ℝ) (hα : 0 ≤ α) :
    MemLp (fun y : ℝ => Real.exp (-α*y/2)) 2 γ := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hy) (by norm_num)

/-- The inverse tilt as an element of the original gamma pivot. -/
noncomputable def cirInverseTiltGammaClass (α : ℝ) (hα : 0 ≤ α) : Lp ℝ 2 γ :=
  (memLp_cirInverseTilt_gamma hν hr α hα).toLp _

include hν hr in
theorem memLp_cirGammaFactor : MemLp (fun y : ℝ => y) 2 γ := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  simpa only [Real.rpow_natCast,id_eq] using DufetelleMath.Probability.integrable_gammaMeasure_rpow hν hr
    (show 0 < ν+(↑(2 : ℕ) : ℝ) from add_pos_of_pos_of_nonneg hν (by positivity))

/-- The inverse tilt is Lipschitz in the gamma square norm with half the
square-integrable norm of the factor as its constant. -/
theorem norm_cirInverseTiltGammaClass_sub_le (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖cirInverseTiltGammaClass hν hr α hα-cirInverseTiltGammaClass hν hr β hβ‖ ≤
      (|α-β|/2)*‖(memLp_cirGammaFactor hν hr).toLp (fun y : ℝ => y)‖ := by
  let A := cirInverseTiltGammaClass hν hr α hα
  let B := cirInverseTiltGammaClass hν hr β hβ
  let Y := (memLp_cirGammaFactor hν hr).toLp (fun y : ℝ => y)
  change ‖A-B‖ ≤ (|α-β|/2)*‖Y‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub A B,(memLp_cirInverseTilt_gamma hν hr α hα).coeFn_toLp,
    (memLp_cirInverseTilt_gamma hν hr β hβ).coeFn_toLp,(memLp_cirGammaFactor hν hr).coeFn_toLp,
    ae_nonneg_gammaMeasure ν rate] with y he hA hB hY hy
  change A y = _ at hA
  change B y = _ at hB
  change Y y = y at hY
  rw [he,Pi.sub_apply,hA,hB,hY,Real.norm_of_nonneg hy,Real.norm_eq_abs]
  exact (cirInverseTilt_increment_le_factor hα hβ hy).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
