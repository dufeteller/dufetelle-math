/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalBaseGarding
import DufetelleMath.MathematicalFinance.CIRGaussianPriceJets

/-! Local light Gårding bounds and physical source jets on compensated initial intervals. -/

open MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {a b ν rate ξ T₀ : ℝ} (ha : 0 < a) (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate)
  (hξ : 0 < ξ)

/-- On every initial interval the five bounded profiles of the compensated light equation
obey a common local Gårding bound. The drift, covariance and operator score use the
order-zero jets extended from the original horizon. -/
theorem cirCompensatedGaussian_localBaseGarding_slices
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) (hT₀ : 0 ≤ T₀) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧
      ∀ (T : Icc (0 : ℝ) T₀) (t : Icc (0 : ℝ) T.val) (j : ℝ)
        [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)],
      let A := BoundedContinuousFunction.const ℝ a
      let D := cirGaussianCompensatedDriftPath ha.le hb.le t
      let C := cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
        (cirGaussianCompensatedCorrelationPath ha.le hb.le ν ξ (ν/rate)) t
      let L := cirGaussianCompensatedOperatorPriceScorePath ha.le hb.le j t
      let Q := cirGaussianCompensatedReactionPath ha.le hb.le t
      let q := cirGaussianLogScoreJet ha.le hb.le hT₀
      let c := cirGaussianCovarianceJet ha.le hb.le hT₀ ν
      HasCIRLocalBaseGarding hν hr ξ j A D C L Q κ β ∧
        (∀ x, A x = a) ∧ (∀ x, D x = a/2 * (1 + q 0 t.val x)) ∧
        (∀ x, C x = c 0 t.val x) ∧ (∀ x, L x = cirPriceBandScore j x - q 0 t.val x) := by
  obtain ⟨κ,β,hκ,hβ,h⟩ := cirCompensatedGaussian_localBaseGarding hb hν hr hξ ha ha₀
  refine ⟨κ,β,hκ,hβ,?_⟩
  intro T t j hμ A D C L Q q c
  have ht : t.val ∈ Icc (0 : ℝ) T₀ := ⟨t.prop.1, t.prop.2.trans T.prop.2⟩
  have hq (x : ℝ) : q 0 t.val x =
      cirGaussianCompensatedPriceDensity_jetRatio b 1 (a * t.val) x := by
    unfold q
    rw [cirGaussianLogScoreJet_zero, projIcc_of_mem hT₀ ht,
      cirGaussianCompensatedPriceDensity_jetRatio, iteratedDeriv_one]
    rfl
  have hD (x : ℝ) : D x = a/2 * (1 + q 0 t.val x) := by
    rw [hq]
    exact cirGaussianCompensatedDriftPath_apply ha.le hb.le t x
  refine ⟨h j T.prop.1 t, fun _ => rfl, hD, ?_, ?_⟩
  · intro x
    unfold C c
    rw [cirGaussianCompensatedCovariancePath_eq ha hb.le (zero_lt_one.trans hν) hr hξ,
      cirGaussianCovarianceJet, cirPriceSourceValueJet_zero, div_mul_eq_mul_div]
    exact congrArg (· / ν) (hD x)
  · intro x
    rw [hq]
    exact cirGaussianCompensatedOperatorPriceScorePath_apply ha.le hb.le j t x

end DufetelleMath.MathematicalFinance
