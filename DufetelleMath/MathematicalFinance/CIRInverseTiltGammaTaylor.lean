/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaNorm
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A quadratic expansion at zero tilt in the original gamma pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

private theorem norm_exp_neg_sub_one_add_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    ‖Real.exp (-x)-1+x‖ ≤ x^2/2 := by
  let f (z : ℝ) := 1-z+z^2/2-Real.exp (-z)
  have he (z : ℝ) : HasDerivAt f (-1+z+Real.exp (-z)) z := by
    have h₀ := (hasDerivAt_id z).const_sub (1 : ℝ)
    have h₁ := ((hasDerivAt_id z).pow 2).div_const 2
    have h₂ := ((hasDerivAt_id z).neg).exp
    convert (h₀.add h₁).sub h₂ using 1
    · funext x
      simp only [f,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.neg_apply,id_eq]
    · simp only [Pi.neg_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,mul_neg]
      ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (show ContinuousOn f (Ici 0) from by fun_prop)
    (fun z hz => (he z).differentiableAt.differentiableWithinAt) (fun z hz => by
      rw [(he z).deriv]
      linarith only [Real.add_one_le_exp (-z)])
  have h := hm (self_mem_Ici (a := (0 : ℝ))) hx hx
  have h₀ : f 0 = 0 := by simp [f]
  rw [h₀] at h
  have hn : 0 ≤ Real.exp (-x)-1+x := by linarith only [Real.add_one_le_exp (-x)]
  rw [Real.norm_of_nonneg hn]
  change 0 ≤ 1-x+x^2/2-Real.exp (-x) at h
  linarith only [h]

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)

local notation "γ" => gammaMeasure ν rate

include hν hr in
/-- The factor-square profile is square-integrable under the original gamma law. -/
theorem memLp_cirGammaFactorSq : MemLp (fun y : ℝ => y^2) 2 γ := by
  have hm : AEStronglyMeasurable (fun y : ℝ => y^2) γ := by fun_prop
  apply (memLp_two_iff_integrable_sq hm).mpr
  have h := DufetelleMath.Probability.integrable_gammaMeasure_rpow hν hr
    (show 0 < ν+(↑(4 : ℕ) : ℝ) from add_pos_of_pos_of_nonneg hν (by positivity))
  simpa only [Real.rpow_natCast,← pow_mul,Nat.reduceMul] using h

/-- The square-root change of gamma weight has a quadratic remainder at
zero tilt in the original `L²` factor norm. -/
theorem norm_cirInverseTiltGammaClass_remainder_zero_le (α : ℝ) (hα : 0 ≤ α) :
    let y := (memLp_cirGammaFactor hν hr).toLp (fun y : ℝ => y)
    let y₂ := (memLp_cirGammaFactorSq hν hr).toLp (fun y : ℝ => y^2)
    ‖cirInverseTiltGammaClass hν hr α hα-cirInverseTiltGammaClass hν hr 0 le_rfl+(α/2) • y‖ ≤
      (α^2/8)*‖y₂‖ := by
  intro y y₂
  let A := cirInverseTiltGammaClass hν hr α hα
  let B := cirInverseTiltGammaClass hν hr 0 le_rfl
  let U := (α/2) • y
  change ‖A-B+U‖ ≤ (α^2/8)*‖y₂‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_add (A-B) U,Lp.coeFn_sub A B,Lp.coeFn_smul (α/2) y,
    (memLp_cirInverseTilt_gamma hν hr α hα).coeFn_toLp,
    (memLp_cirInverseTilt_gamma hν hr 0 le_rfl).coeFn_toLp,
    (memLp_cirGammaFactor hν hr).coeFn_toLp,(memLp_cirGammaFactorSq hν hr).coeFn_toLp,
    ae_nonneg_gammaMeasure ν rate] with z hAdd hSub hU hA hB hy hy₂ hz
  change A z = Real.exp (-α*z/2) at hA
  change B z = Real.exp (-0*z/2) at hB
  change y z = z at hy
  change y₂ z = z^2 at hy₂
  change U z = (α/2) • y z at hU
  rw [hAdd,Pi.add_apply,hSub,Pi.sub_apply,hU,hA,hB,hy,hy₂,smul_eq_mul,neg_zero,zero_mul,zero_div,Real.exp_zero,
    Real.norm_of_nonneg (sq_nonneg _)]
  have h := norm_exp_neg_sub_one_add_le_half_sq (show 0 ≤ α*z/2 by positivity)
  rw [show -(α*z/2) = -α*z/2 by ring, show α*z/2 = α/2*z by ring] at h
  exact h.trans_eq (by ring)

end DufetelleMath.MathematicalFinance
