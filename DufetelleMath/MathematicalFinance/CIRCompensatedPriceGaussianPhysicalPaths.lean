/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianProfiles
import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianCurrent

/-! Physical coefficient paths determined by the compensated Gaussian marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace DufetelleMath.MathematicalFinance

/-- The spatial derivative of a relative price jet has its quotient-rule normal form. -/
theorem hasDerivAt_cirGaussianCompensatedPriceDensity_jetRatio {b : ℝ} (hb : 1 ≤ b)
    (k : ℕ) (v x : ℝ) :
    HasDerivAt (cirGaussianCompensatedPriceDensity_jetRatio b k v)
      (cirGaussianCompensatedPriceDensity_jetRatio b (k+1) v x-
        cirGaussianCompensatedPriceDensity_jetRatio b k v x*
          cirGaussianCompensatedPriceDensity_jetRatio b 1 v x) x := by
  let P := gaussianReal ((v.toNNReal : ℝ)/2) v.toNNReal
  let Q := cirGaussianCompensatedPriceDensity b v.toNNReal
  have hPos : 0 < Q x := (cirConvolvedStationaryPriceDensity_normalized hb P).1 x
  have hJ : HasDerivAt (iteratedDeriv k Q) (iteratedDeriv (k+1) Q x) x :=
    hasDerivAt_cirConvolvedStationaryPriceDensity_priceJet hb P k x
  have hQ : HasDerivAt Q (iteratedDeriv 1 Q x) x := by
    have h := hasDerivAt_cirConvolvedStationaryPriceDensity_priceJet hb P 0 x
    change HasDerivAt (iteratedDeriv 0 Q) (iteratedDeriv 1 Q x) x at h
    simpa only [iteratedDeriv_zero] using h
  have h := hJ.div hQ hPos.ne'
  change HasDerivAt (fun z => iteratedDeriv k Q z/Q z)
    (iteratedDeriv (k+1) Q x/Q x-iteratedDeriv k Q x/Q x*(iteratedDeriv 1 Q x/Q x)) x
  convert h using 1
  field_simp [hPos.ne']

variable {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B" => BoundedContinuousFunction ℝ ℝ
local notation "J[" k "]" => cirGaussianCompensatedPriceDensity_ratioPath (T := T) ha hb k

/-- The horizontal coefficient of the compensated Gaussian marginal. -/
noncomputable def cirGaussianCompensatedDriftPath : C(Θ,B) := (a/2) • (1+J[1])

/-- The reaction coefficient extends the time score continuously to the initial date. -/
noncomputable def cirGaussianCompensatedReactionPath : C(Θ,B) := (a/2) • (J[1]+J[2])

/-- The localized test score subtracts the logarithmic derivative of its band weight. -/
noncomputable def cirGaussianCompensatedTestScorePath (j : ℝ) : C(Θ,B) :=
  J[1] - ContinuousMap.const _ (BoundedContinuousFunction.mkOfBound
    ⟨cirPriceBandScore j,(contDiff_cirPriceBandScore j).continuous⟩ 2 (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_cirPriceBandScore_le j x)
        (norm_cirPriceBandScore_le j y)).trans_eq (by norm_num))))

/-- The spatial form adds its price score to the test gradient. This path supplies the negative of the paper's test correction. -/
noncomputable def cirGaussianCompensatedOperatorPriceScorePath (j : ℝ) : C(Θ,B) :=
  -cirGaussianCompensatedTestScorePath ha hb j

/-- The compensation determines the correlation throughout the Gaussian reference. -/
noncomputable def cirGaussianCompensatedCorrelationPath (ν ξ θ : ℝ) : C(Θ,B) :=
  (Real.sqrt θ/(ν*ξ*Real.sqrt a)) • cirGaussianCompensatedDriftPath ha hb

theorem cirGaussianCompensatedDriftPath_apply (t : Θ) (x : ℝ) :
    cirGaussianCompensatedDriftPath ha hb t x =
      (a/2)*(1+cirGaussianCompensatedPriceDensity_jetRatio b 1 (a*t) x) := rfl

theorem cirGaussianCompensatedReactionPath_apply (t : Θ) (x : ℝ) :
    cirGaussianCompensatedReactionPath ha hb t x =
      (a/2)*(cirGaussianCompensatedPriceDensity_jetRatio b 1 (a*t) x+
        cirGaussianCompensatedPriceDensity_jetRatio b 2 (a*t) x) := rfl

theorem cirGaussianCompensatedTestScorePath_apply (j : ℝ) (t : Θ) (x : ℝ) :
    cirGaussianCompensatedTestScorePath ha hb j t x =
      cirGaussianCompensatedPriceDensity_jetRatio b 1 (a*t) x-cirPriceBandScore j x := rfl

theorem cirGaussianCompensatedOperatorPriceScorePath_apply (j : ℝ) (t : Θ) (x : ℝ) :
    cirGaussianCompensatedOperatorPriceScorePath ha hb j t x =
      cirPriceBandScore j x-cirGaussianCompensatedPriceDensity_jetRatio b 1 (a*t) x := by
  change -(cirGaussianCompensatedPriceDensity_jetRatio b 1 (a*t) x-cirPriceBandScore j x) = _
  rw [neg_sub]

theorem cirGaussianCompensatedCorrelationPath_apply (ν ξ θ : ℝ) (t : Θ) (x : ℝ) :
    cirGaussianCompensatedCorrelationPath ha hb ν ξ θ t x =
      (Real.sqrt θ/(ν*ξ*Real.sqrt a))*cirGaussianCompensatedDriftPath ha hb t x := rfl

end DufetelleMath.MathematicalFinance
