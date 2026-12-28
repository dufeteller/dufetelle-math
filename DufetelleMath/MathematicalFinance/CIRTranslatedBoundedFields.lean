/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerScoreTranslation
import DufetelleMath.MathematicalFinance.CIRPriceAdjointCoordinates

/-! Physical coefficient and test-score translations as time-field classes. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d

/-- The corrected score field is the coefficient translation plus the
price localization correction in the horizontal coordinate. -/
noncomputable def cirBochnerTranslatedScore (d : ℝ) (vertical : Bool) (b : W) : W :=
  P d b+(if vertical then 0 else cirBochnerPriceScoreCorrection (lt_trans zero_lt_one hν) hr j heavy d)

theorem cirBochnerPriceShiftCoefficient_ae (d : ℝ) (b : W) :
    P d b =ᵐ[τ] fun t => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j d heavy (b t) :=
  (cirPriceShiftCoefficientMap (lt_trans zero_lt_one hν) hr j d heavy).coeFn_compLpL b

/-- The time-class score agrees with the exact spatial adjoint score
at almost every time. -/
theorem cirBochnerTranslatedScore_ae (d : ℝ) (vertical : Bool) (b : W) :
    cirBochnerTranslatedScore hν hr j heavy d vertical b =ᵐ[τ]
      fun t => cirPriceShiftTestScore hν hr j d heavy vertical (b t) := by
  cases vertical
  · let Q := cirBochnerPriceScoreCorrection (T := T) (lt_trans zero_lt_one hν) hr j heavy d
    filter_upwards [Lp.coeFn_add (P d b) Q,cirBochnerPriceShiftCoefficient_ae hν hr j heavy d b,
      cirBochnerPriceScoreCorrection_ae (T := T) (lt_trans zero_lt_one hν) hr j heavy d] with t hs hp hq
    change (P d b+Q : W) t = _
    change Q t = _ at hq
    rw [hs,Pi.add_apply,hp,hq]
    rfl
  · simpa only [cirBochnerTranslatedScore,ite_true,add_zero,cirPriceShiftTestScore] using
      cirBochnerPriceShiftCoefficient_ae hν hr j heavy d b

/-- Smooth raw score translations remain smooth after the physical
normalization for the translated test scores. -/
theorem contDiff_cirBochnerTranslatedScore (n : ℕ) (vertical : Bool) (b : W)
    (h : ContDiff ℝ n (fun d => P d b)) :
    ContDiff ℝ n (fun d => cirBochnerTranslatedScore hν hr j heavy d vertical b) := by
  cases vertical
  · exact h.add (contDiff_cirBochnerPriceScoreCorrection (T := T) (lt_trans zero_lt_one hν) hr j heavy n)
  · simpa only [cirBochnerTranslatedScore,ite_true,add_zero] using h

end DufetelleMath.MathematicalFinance
