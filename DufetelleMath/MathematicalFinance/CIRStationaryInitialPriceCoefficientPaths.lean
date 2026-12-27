/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceDensity
import DufetelleMath.MathematicalFinance.CIRStationaryCenteredPricePathGarding

/-! Physical price drift and test score for the stationary density of Theorem 19.1. -/

open Set

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The horizontal test correction subtracts the logarithmic score of the
energy weight from the logarithmic score of the physical reference. -/
noncomputable def cirStationaryPriceTestScore (b j x : ℝ) : ℝ :=
  b*cirPriceBandScore 0 x-cirPriceBandScore j x

theorem cirStationaryPriceTestScore_eq {b : ℝ} (hb : 1 ≤ b) (j x : ℝ) :
    cirStationaryPriceTestScore b j x = deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x -
      deriv (fun z => Real.log (cirPriceBandWeight j z)) x := by
  rw [deriv_cirStationaryPriceDensity_div hb,(cirPriceBandWeight_logDeriv j x).1.deriv]
  rfl

theorem abs_cirStationaryPriceTestScore_le {b : ℝ} (hb : 0 ≤ b) (j x : ℝ) :
    |cirStationaryPriceTestScore b j x| ≤ b+1 := by
  have h₀ : |cirPriceBandScore 0 x| ≤ 1 := by simpa only [Real.norm_eq_abs] using norm_cirPriceBandScore_le 0 x
  have h₁ : |cirPriceBandScore j x| ≤ 1 := by simpa only [Real.norm_eq_abs] using norm_cirPriceBandScore_le j x
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg hb]
  exact add_le_add ((mul_le_mul_of_nonneg_left h₀ hb).trans_eq (mul_one _)) h₁

private noncomputable def boundedUniformRealPrice (f : ℝ → ℝ) (hf : Continuous f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (B+B) fun x y => by
    change dist (f x) (f y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub ..).trans (add_le_add (hB x) (hB y))

/-- The stationary physical horizontal drift as a constant-in-time price path. -/
noncomputable def cirStationaryBoundedPriceDriftPath {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ) :=
  ContinuousMap.const _ (boundedUniformRealPrice (cirStationaryPriceDrift a b)
    (contDiff_cirStationaryPriceDrift a b).continuous
    (fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (abs_cirStationaryPriceDrift_add_deriv_le ha hb x)))

/-- The stationary physical score correction as a constant-in-time price path. -/
noncomputable def cirStationaryBoundedPriceTestScorePath {T b : ℝ} (hb : 0 ≤ b) (j : ℝ) :
    C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ) :=
  ContinuousMap.const _ (boundedUniformRealPrice (cirStationaryPriceTestScore b j)
    (((contDiff_cirPriceBandScore 0).continuous.const_mul b).sub (contDiff_cirPriceBandScore j).continuous)
    (abs_cirStationaryPriceTestScore_le hb j))

/-- The spatial form adds its price score to the test gradient, so its score is the negative of the paper's correction. -/
noncomputable def cirStationaryOperatorPriceScorePath {T b : ℝ} (hb : 0 ≤ b) (j : ℝ) :
    C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ) :=
  -cirStationaryBoundedPriceTestScorePath hb j

/-- The operator price score equals the band log derivative minus the physical log derivative. -/
theorem cirStationaryOperatorPriceScorePath_apply {T b : ℝ} (hb : 1 ≤ b)
    (j : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirStationaryOperatorPriceScorePath (zero_le_one.trans hb) j t x =
      deriv (fun z => Real.log (cirPriceBandWeight j z)) x -
      deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x := by
  change -cirStationaryPriceTestScore b j x = _
  rw [cirStationaryPriceTestScore_eq hb,neg_sub]

/-- The stationary operator price score transforms by the two band scores when changing centers. -/
theorem cirStationaryOperatorPriceScorePath_changeCenter {T b : ℝ} (hb : 1 ≤ b)
    (j k : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirStationaryOperatorPriceScorePath (zero_le_one.trans hb) j t x =
      cirStationaryOperatorPriceScorePath (zero_le_one.trans hb) k t x+cirPriceBandScore j x-cirPriceBandScore k x := by
  change -(b*cirPriceBandScore 0 x-cirPriceBandScore j x) =
    -(b*cirPriceBandScore 0 x-cirPriceBandScore k x)+cirPriceBandScore j x-cirPriceBandScore k x
  ring

/-- The coefficient paths recover the exact paper formulas at every date and longitude. -/
theorem cirStationaryBoundedPricePaths_apply {T a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (j : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    cirStationaryBoundedPriceDriftPath ha (zero_le_one.trans hb) t x =
      (a/2)*(1+deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x) ∧
    cirStationaryBoundedPriceTestScorePath (zero_le_one.trans hb) j t x =
      deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x -
        deriv (fun z => Real.log (cirPriceBandWeight j z)) x :=
  ⟨cirStationaryPriceDrift_eq hb a x,cirStationaryPriceTestScore_eq hb j x⟩

end DufetelleMath.MathematicalFinance
