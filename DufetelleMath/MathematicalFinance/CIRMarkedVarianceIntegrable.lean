/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedPhysicalSlice
import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw
import DufetelleMath.MathematicalFinance.CIRJointDirectionProduct

/-! Integrability of the actual price variance at each date. -/

open MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)

theorem HasCIRSpaceTimeLaw.integrable_markedVariance (ν rate a : ℝ)
    {ρ : Θ → Measure Z} (hρ : HasCIRSpaceTimeLaw ρ)
    (w : Θ × ℝ → ℝ) (e : D) (t : Θ) (hw : Measurable (fun x => w (t,x)))
    {C : ℝ} (hb : ∀ x, |w (t,x)| ≤ C) :
    Integrable (cirMarkedPriceVariance ν rate a w (cirJointVarianceValue e) t) (ρ t) := by
  have hi : Integrable (Prod.snd : Z → ℝ) (ρ t) := by
    refine (integrable_norm_iff measurable_snd.aestronglyMeasurable).mp ?_
    simpa only [Real.norm_eq_abs,pow_one] using (hρ.2.2.1 1).1 t
  have hv : Integrable (fun z : Z => cirMarketPriceVariance ν rate a w (t,z.1) z.2) (ρ t) := by
    refine (((hi.const_mul rate).div_const ν).const_mul a).mul_bdd (c := 1+C)
      (measurable_const.add (hw.comp measurable_fst)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => (norm_add_le (1 : ℝ) (w (t,z.1))).trans
      (add_le_add (le_of_eq (norm_one : ‖(1:ℝ)‖ = 1)) (hb z.1))
  refine hv.mul_bdd (c := 1+‖e‖)
    (measurable_const.add (cirJointVarianceValue_measurable e t)).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => (norm_add_le (1 : ℝ) (cirJointVarianceValue e t z)).trans
    (add_le_add (le_of_eq (norm_one : ‖(1:ℝ)‖ = 1)) (cirJointVarianceValue_bound e t z))

end DufetelleMath.MathematicalFinance
