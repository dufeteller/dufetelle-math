/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingReference

/-! The two reference products supply the profiles of every pricing interval. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
variable (T : Icc (0 : ℝ) T₀) (hT : 0 < T.val)

private theorem continuous_of_bounded_price {g : BoundedContinuousFunction ℝ ℝ} {f : ℝ → ℝ}
    (h : ∀ x, g x = f x) : Continuous f :=
  (funext h : ⇑g = f) ▸ g.continuous

include hT in
theorem cirCompensatedGaussian_pricingReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) (hT₀ : 0 < T₀) :
    HasCIRPricingReference ν rate (cirGaussianCompensatedPriceDensityAt a b)
      (fun z : I => cirGaussianLogScoreJet ha.le hb.le hT₀.le 0 z.val)
      (fun z => cirGaussianCovarianceJet ha.le hb.le hT₀.le ν 0 z.val)
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x)
      (initialIntervalTimeInclusion T.prop.2) := by
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  have hbnd := exists_cirGaussianMassPriceProfile_bound ha hb.le T.val
  have hp := isCIRMovingRatio_of_paths hT (cirGaussianMassPriceProfile a b)
    (cirGaussianCompensatedOperatorPriceScorePath ha.le hb.le 0)
    (cirGaussianCompensatedReactionPath ha.le hb.le) (M := hbnd.choose)
    (fun t _ => contDiff_cirGaussianMassPriceProfile hb.le a t)
    (fun t ht => hbnd.choose_spec.2 ⟨t,ht⟩)
    (fun x => (continuous_cirGaussianMassPriceProfile hb.le a x).continuousOn)
    (deriv_cirGaussianMassPriceProfile ha hb.le)
    (hasDerivAt_cirGaussianMassPriceProfile_time ha hb.le)
  have hQ := isCIRRegularReference_gaussian hν hr T.val ha hb.le
  refine ⟨_,_,(fun t ht => ⟨hQ.1 ⟨t,ht⟩,fun _ => rfl⟩),hp,?_⟩
  have hbases := cirCompensatedGaussian_localBaseGarding_slices ha hb hν hr hξ ha₀ hT₀.le
  intro t
  have co := hbases.choose_spec.choose_spec.2.2 T t 0
  refine ⟨continuous_of_bounded_price co.2.2.2.1,?_,?_⟩
  · intro x
    have hl := co.2.2.2.2 x
    exact (deriv_cirGaussianMassPriceProfile ha hb.le t x).trans
      (congrArg (fun y => -y * cirGaussianMassPriceProfile a b t.val x) hl)
  · intro x
    rw [projIcc_of_mem hT.le t.prop]
    rfl

include hT in
theorem cirPointwiseStationary_pricingReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) {M : ℝ}
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRPricingReference ν rate (fun _ => cirStationaryPriceDensity b)
      (fun z : I => cirStationaryPriceScoreJet b 0 z.val)
      (fun z => cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ 0 z.val)
      (fun _ _ => 0) (initialIntervalTimeInclusion T.prop.2) := by
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  have hbnd := exists_cirStationaryMassPriceProfile_bound hb.le
  have hp := isCIRMovingRatio_of_paths hT (fun _ => cirStationaryMassPriceProfile b)
    (cirStationaryOperatorPriceScorePath (zero_le_one.trans hb.le) 0) 0 (M := hbnd.choose)
    (fun _ _ => contDiff_cirStationaryMassPriceProfile b)
    (fun _ _ => hbnd.choose_spec.2) (fun _ => continuousOn_const)
    (deriv_cirStationaryMassPriceProfile hb.le)
    (fun t _ => hasDerivAt_cirStationaryMassPriceProfile_time b t.val)
  have hQ := isCIRRegularReference_stationary hν hr T.val hb.le
  refine ⟨_,_,(fun t ht => ⟨hQ.1 ⟨t,ht⟩,fun _ => rfl⟩),hp,?_⟩
  have hbases := cirPointwiseStationary_baseSlices ha hb hν hr hξ hr₀ hr₁ hT₀.le ρ hρb ha₀ s hρ hρB
  intro t
  have co := hbases.choose_spec.choose_spec.2.2 T t 0
  refine ⟨continuous_of_bounded_price co.2.2.2.1,?_,?_⟩
  · intro x
    have hl := co.2.2.2.2 x
    exact (deriv_cirStationaryMassPriceProfile hb.le t x).trans
      (congrArg (fun y => -y * cirStationaryMassPriceProfile b x) hl)
  · intro x
    rw [projIcc_of_mem hT.le t.prop]
    rfl

end DufetelleMath.MathematicalFinance
