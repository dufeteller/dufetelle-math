/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGarding

/-! Identification of the compensated bounded coefficient paths with their physical formulas. -/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The compensated bounded drift path is the physical current divided by the Gaussian price density. -/
theorem cirGaussianCompensatedDriftPath_eq_current {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirGaussianCompensatedDriftPath ha hb t x =
      cirGaussianCompensatedPriceCurrent a b t x/cirGaussianCompensatedPriceDensityAt a b t x := by
  let v := (a*(t : ℝ)).toNNReal
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  have hQ : 0 < Q x := (cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)).1 x
  change (a/2)*(1+iteratedDeriv 1 Q x/Q x) = (a/2)*(Q x+deriv Q x)/Q x
  rw [iteratedDeriv_one]
  field_simp [hQ.ne']

/-- The physical test score subtracts the logarithmic derivative of its localization weight. -/
theorem cirGaussianCompensatedTestScorePath_eq_logDeriv {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (j : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirGaussianCompensatedTestScorePath ha hb j t x =
      deriv (cirGaussianCompensatedPriceDensityAt a b t) x/cirGaussianCompensatedPriceDensityAt a b t x-
        deriv (fun z => Real.log (cirPriceBandWeight j z)) x := by
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  change iteratedDeriv 1 Q x/Q x-cirPriceBandScore j x = _
  rw [iteratedDeriv_one,(cirPriceBandWeight_logDeriv j x).1.deriv]
  rfl

/-- The operator uses the band score minus the log derivative of the Gaussian reference. -/
theorem cirGaussianCompensatedOperatorPriceScorePath_eq_logDeriv {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (j : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirGaussianCompensatedOperatorPriceScorePath ha hb j t x =
      deriv (fun z => Real.log (cirPriceBandWeight j z)) x-
        deriv (cirGaussianCompensatedPriceDensityAt a b t) x/cirGaussianCompensatedPriceDensityAt a b t x := by
  change -(cirGaussianCompensatedTestScorePath ha hb j t x) = _
  rw [cirGaussianCompensatedTestScorePath_eq_logDeriv,neg_sub]

/-- The operator price scores at different centers differ precisely by the two band scores. -/
theorem cirGaussianCompensatedOperatorPriceScorePath_changeCenter {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (j k : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirGaussianCompensatedOperatorPriceScorePath ha hb j t x =
      cirGaussianCompensatedOperatorPriceScorePath ha hb k t x+cirPriceBandScore j x-cirPriceBandScore k x := by
  rw [cirGaussianCompensatedOperatorPriceScorePath_apply,cirGaussianCompensatedOperatorPriceScorePath_apply]
  ring

/-- The normalized horizontal factor coefficient equals exactly the compensated flux multiplier `D/ν`. -/
theorem cirGaussianCompensatedCovariancePath_eq {a b T ν rate ξ : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (hν : 0 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
      (cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate)) t x =
        cirGaussianCompensatedDriftPath ha.le hb t x/ν := by
  have hs : Real.sqrt (rate/ν)*Real.sqrt (ν/rate) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hr.le hν.le)]
    rw [show (rate/ν)*(ν/rate) = 1 by field_simp [hν.ne',hr.ne'],Real.sqrt_one]
  let D := cirGaussianCompensatedDriftPath ha.le hb t x
  change (Real.sqrt a*ξ*Real.sqrt (rate/ν))*((Real.sqrt (ν/rate)/(ν*ξ*Real.sqrt a))*D) = D/ν
  calc
    _ = (Real.sqrt (rate/ν)*Real.sqrt (ν/rate))*((Real.sqrt a*ξ)/(ν*ξ*Real.sqrt a))*D := by ring
    _ = _ := by
      rw [hs,one_mul]
      field_simp [hν.ne',hξ.ne',(Real.sqrt_pos.2 ha).ne']

end DufetelleMath.MathematicalFinance
