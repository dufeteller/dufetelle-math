/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPointwiseLightEquation
import DufetelleMath.MathematicalFinance.CIRStationaryPriceScoreJet

/-! The stationary Gårding estimate and coefficient representatives,
with the exact restriction used by the physical equations. -/

open MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

/-- The stationary spatial forms have one Gårding estimate at every
localization center and date of every initial subinterval. Their four
coefficient profiles realize the order-zero jets of the full reference. -/
theorem cirPointwiseStationary_baseSlices (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 ≤ T₀) (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) {M : ℝ}
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧
      ∀ (T : Icc (0 : ℝ) T₀) (t : Icc (0 : ℝ) T.val) (j : ℝ)
        [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)],
      let incl := initialIntervalTimeInclusion T.property.2
      let ρT := fun z => ρ (incl z)
      let A := BoundedContinuousFunction.const ℝ a
      let D := cirStationaryBoundedPriceDriftPath ha.le (zero_le_one.trans hb.le) t
      let C := cirLocalBaseCovarianceSlice ρT ν rate a ξ (fun z => hρb (incl z))
        (cirPointwiseStationary_contDiff_one ρT s (fun k hk z => hρ k hk (incl z))) t
      let L := cirStationaryOperatorPriceScorePath (zero_le_one.trans hb.le) j t
      let q := cirStationaryPriceScoreJet b
      let c := cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ
      HasCIRLocalBaseGarding hν hr ξ j A D C L 0 κ β ∧
      (∀ x, A x = a) ∧ (∀ x, D x = a/2 * (1 + q 0 t.val x)) ∧
      (∀ x, C x = c 0 t.val x) ∧ (∀ x, L x = cirPriceBandScore j x - q 0 t.val x) := by
  obtain ⟨κ,β,hκ,hβ,h⟩ :=
    cirPointwiseStationary_localBaseGarding_of_priceDerivatives hb hν hr hξ hr₀ hr₁ ρ
      ha hT₀ hρb ha₀ s hρ hρB
  refine ⟨κ,β,hκ,hβ,?_⟩
  intro T t j hLight incl ρT A D C L q c
  obtain ⟨K,hK,hG⟩ := h (incl t)
  have he (x : ℝ) : C x = c 0 t.val x :=
    cirLocalBaseCovarianceSlice_eq_jet ρ ν rate a ξ ha.le hT₀ hρb
      (cirPointwiseStationary_contDiff_one ρ s hρ) (incl t) x
  have hKC : K = C := BoundedContinuousFunction.ext fun x => (hK x).trans (he x).symm
  subst K
  refine ⟨hG j,fun _ => rfl,?_,he,?_⟩
  · intro x
    rw [show q 0 t.val x = _ from cirStationaryPriceScoreJet_zero b t.val x]
    exact (cirStationaryBoundedPricePaths_apply ha.le hb.le j t x).1
  · intro x
    rw [show q 0 t.val x = _ from cirStationaryPriceScoreJet_zero b t.val x]
    exact (cirStationaryOperatorPriceScorePath_apply hb.le j t x).trans
      (congrArg (· - deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x)
        (cirPriceBandWeight_logDeriv j x).1.deriv)

end DufetelleMath.MathematicalFinance
