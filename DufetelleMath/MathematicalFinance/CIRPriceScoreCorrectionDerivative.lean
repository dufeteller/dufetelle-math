/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficientDerivative
import DufetelleMath.MathematicalFinance.CIRPriceBandScoreDerivative

/-! The derivative of the change in the logarithmic localization score. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)

private theorem norm_deriv_cirPriceBandScore_le (x : ℝ) : ‖deriv (cirPriceBandScore j) x‖ ≤ 1 := by
  let s := Real.sqrt (1+(x-j)^2)
  have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt (show 1 ≤ 1+(x-j)^2 by linarith [sq_nonneg (x-j)])
  have h₁ : 0 < s^3 := pow_pos (zero_lt_one.trans_le hs) _
  have h₃ : 1 ≤ s^3 := one_le_pow₀ hs
  rw [(hasDerivAt_cirPriceBandScore j x).deriv]
  change |(-1)/(s^3)| ≤ 1
  rw [abs_div,abs_of_pos h₁,abs_neg,abs_one,div_le_one h₁]
  exact h₃

private theorem memLp_cirPriceBandScore :
    MemLp (fun z : ℝ × ℝ => cirPriceBandScore j z.1) ⊤ μe :=
  memLp_top_of_bound ((cirPriceBandScore_lipschitz j).continuous.comp continuous_fst).aestronglyMeasurable
    1 (ae_of_all _ fun z => norm_cirPriceBandScore_le j z.1)

private theorem memLp_cirPriceBandScore_deriv :
    MemLp (fun z : ℝ × ℝ => deriv (cirPriceBandScore j) z.1) ⊤ μe :=
  memLp_top_of_bound ((cirPriceBandScore_deriv_lipschitz j).continuous.comp continuous_fst).aestronglyMeasurable
    1 (ae_of_all _ fun z => norm_deriv_cirPriceBandScore_le j z.1)

/-- The derivative of the logarithmic score as a bounded CIR coefficient. -/
noncomputable def cirPriceBandScoreDerivativeCoefficient (ν rate j : ℝ) (heavy : Bool) :
    Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy) :=
  (memLp_cirPriceBandScore_deriv (ν := ν) (rate := rate) j heavy).toLp
    (fun z => deriv (cirPriceBandScore j) z.1)

include hν hr in
/-- The price-score correction of a translated weak test differentiates
to the negative derivative of the logarithmic localization score. -/
theorem hasDerivAt_cirPriceShiftScoreCorrection_zero :
    HasDerivAt (fun d => cirPriceShiftScoreCorrection ν rate j d heavy)
      (-cirPriceBandScoreDerivativeCoefficient ν rate j heavy) 0 := by
  let f (z : ℝ × ℝ) := cirPriceBandScore j z.1
  let b : B := (memLp_cirPriceBandScore (ν := ν) (rate := rate) j heavy).toLp f
  let bₓ := cirPriceBandScoreDerivativeCoefficient ν rate j heavy
  have hb : b =ᵐ[μe] f := (memLp_cirPriceBandScore (ν := ν) (rate := rate) j heavy).coeFn_toLp
  have hbₓ : bₓ =ᵐ[μe] fun z => deriv (fun x => f (x,z.2)) z.1 :=
    (memLp_cirPriceBandScore_deriv (ν := ν) (rate := rate) j heavy).coeFn_toLp
  have hLip (x t y : ℝ) : ‖deriv (fun z => f (z,y)) x-deriv (fun z => f (z,y)) t‖ ≤ 3*|x-t| := by
    have e := (cirPriceBandScore_deriv_lipschitz j).dist_le_mul x t
    simpa only [f,Real.dist_eq,Real.norm_eq_abs,NNReal.coe_ofNat] using e
  have hDif := hasDerivAt_cirPriceShiftCoefficient_zero hν hr j heavy b bₓ f hb hbₓ
    (fun _ x => (hasDerivAt_cirPriceBandScore j x).differentiableAt) (by norm_num : (0 : ℝ) ≤ 3) hLip
  have he (d : ℝ) : b-cirPriceShiftCoefficient hν hr j d heavy b = cirPriceShiftScoreCorrection ν rate j d heavy := by
    let P := cirPriceShiftCoefficient hν hr j d heavy b
    change b-P = _
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub b P,hb,cirPriceShiftCoefficient_ae hν hr j d heavy b,
      (quasiMeasurePreserving_cirPriceShift hν hr j d heavy).ae_eq_comp hb,
      cirPriceShiftScoreCorrection_ae (ν := ν) (rate := rate) j d heavy] with z h₁ h₂ h₃ h₄ h₅
    change P z = b (z.1+d,z.2) at h₃
    change b (z.1+d,z.2) = f (z.1+d,z.2) at h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄,h₅]
  have hc := (hasDerivAt_const 0 b).fun_sub hDif
  simpa only [he,zero_sub,bₓ] using hc

end DufetelleMath.MathematicalFinance
