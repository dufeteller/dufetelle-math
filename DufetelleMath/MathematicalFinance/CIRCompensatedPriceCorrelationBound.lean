/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPriceConvolutionNormalization
import DufetelleMath.MathematicalFinance.CIRProductCompensation

/-! Physical price current and correlation cap for the convolved reference. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- Convolution preserves the sharp score bound from the stationary price profile. -/
theorem abs_cirConvolvedStationaryPriceDensity_score_le {b : ℝ} (hb : 1 ≤ b)
    (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    |deriv (cirConvolvedStationaryPriceDensity b P) x / cirConvolvedStationaryPriceDensity b P x| ≤ b := by
  obtain ⟨_,_,h⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb 1
  have hD := ((h P).2 1 le_rfl x).1
  simp only [iteratedDeriv_one] at hD
  let q := cirStationaryPriceDensity b
  let Q := cirConvolvedStationaryPriceDensity b P
  have hPos : 0 < Q x := (h P).1 x
  have hLoc (z : ℝ) : ‖deriv q z‖ ≤ b*q z := by
    have hz : 0 < q z := (cirStationaryPriceDensity_positive_and_mass hb).1 z
    have he := deriv_cirStationaryPriceDensity_div hb z
    have hScore : |b*cirPriceBandScore 0 z| ≤ b := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hb)]
      exact mul_le_of_le_one_right (zero_le_one.trans hb) (norm_cirPriceBandScore_le 0 z)
    change deriv q z / q z = b*cirPriceBandScore 0 z at he
    rw [← he, abs_div, abs_of_pos hz] at hScore
    exact (div_le_iff₀ hz).mp hScore
  have hComp (y : ℝ) : ‖deriv q (x+y)‖ ≤ b*q (x+y) := hLoc (x+y)
  have hqi : Integrable (fun y => q (x+y)) P := integrable_cirStationaryPriceDensity_translate hb P x
  have hn : ‖deriv Q x‖ ≤ b*Q x := calc
    ‖deriv Q x‖ = ‖∫ y, deriv q (x+y) ∂P‖ := congrArg norm hD
    _ ≤ ∫ y, ‖deriv q (x+y)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ y, b*q (x+y) ∂P := integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
      (hqi.const_mul _) (ae_of_all _ hComp)
    _ = b*Q x := integral_const_mul _ _
  change |deriv Q x / Q x| ≤ b
  rw [abs_div,abs_of_pos hPos,div_le_iff₀ hPos]
  exact hn

/-- The normalized horizontal current of the compensated constant-variance reference. -/
noncomputable def cirConvolvedStationaryPriceDrift (a b : ℝ) (P : Measure ℝ) (x : ℝ) : ℝ :=
  (a/2)*(1+deriv (cirConvolvedStationaryPriceDensity b P) x/cirConvolvedStationaryPriceDensity b P x)

/-- The pointwise correlation in the interior is bounded by the stated prefactor,
uniformly over the convolution probability and all prices and factor values. -/
theorem cirConvolvedStationaryPriceCorrelation_le {a b ν ξ θ y : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hν : 0 < ν) (hξ : 0 < ξ) (hθ : 0 < θ) (hy : 0 < y)
    (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    |cirConvolvedStationaryPriceDrift a b P x*(y/ν) /
      ((ξ*Real.sqrt y)*Real.sqrt (a*(y/θ)))| ≤ Real.sqrt a*Real.sqrt θ*(1+b)/(2*ν*ξ) := by
  have hD : |cirConvolvedStationaryPriceDrift a b P x| ≤ (a/2)*(1+b) := by
    rw [cirConvolvedStationaryPriceDrift,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a/2)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
      (by rw [abs_one]; gcongr; exact abs_cirConvolvedStationaryPriceDensity_score_le hb P x)) (by positivity)
  rw [cirCompensatingCorrelation_eq hν hξ hθ hy ha,abs_div,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg θ),abs_of_nonneg (by positivity : 0 ≤ ν*ξ*Real.sqrt a)]
  calc
    _ ≤ (a/2)*(1+b)*Real.sqrt θ/(ν*ξ*Real.sqrt a) := by gcongr
    _ = _ := by
      have hs := Real.sq_sqrt ha.le
      field_simp [Real.sqrt_ne_zero'.mpr ha,hν.ne',hξ.ne']
      rw [hs]

end DufetelleMath.MathematicalFinance
