/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianJointLawWeakIntegral

/-! The compensated joint probability path solves the physical weak forward law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace DufetelleMath.MathematicalFinance

/-- Expectations of compact interior tests under the compensated physical law differentiate
according to the original two-coordinate forward generator. -/
theorem hasDerivAt_cirCompensatedGaussianJointLaw_forward {a b κ θ ξ t : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ) (ht : 0 < t)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) :
    let ν := 2*κ*θ/ξ^2
    let rate := 2*κ/ξ^2
    let q := cirGaussianCompensatedPriceDensityAt a b t
    let J := cirGaussianCompensatedPriceCurrent a b t
    let μ := cirGaussianCompensatedJointLaw b ν rate (a*t).toNNReal
    let X (z : ℝ × ℝ) := fderiv ℝ φ z (1,0)
    let Y (z : ℝ × ℝ) := fderiv ℝ φ z (0,1)
    let XX (z : ℝ × ℝ) := fderiv ℝ X z (1,0)
    let XY (z : ℝ × ℝ) := fderiv ℝ X z (0,1)
    let YY (z : ℝ × ℝ) := fderiv ℝ Y z (0,1)
    HasDerivAt (fun s => ∫ z, φ z ∂cirGaussianCompensatedJointLaw b ν rate (a*s).toNNReal)
      ((a/2)*(∫ z, (XX z-X z)*(z.2/θ) ∂μ)+
        (∫ z, (κ*(θ-z.2))*Y z ∂μ)+(ξ^2/2)*(∫ z, z.2*YY z ∂μ)+
        ∫ z, (J z.1/q z.1)*(z.2/ν)*XY z ∂μ) t := by
  intro ν rate q J μ X Y XX XY YY
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hr : 0 < rate := by dsimp only [rate]; positivity
  let v := (a*t).toNNReal
  let I := cirCompensatedGammaStripIntegral ν rate
  have hq (x : ℝ) : 0 < q x := (cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)).1 x
  have hXI : tsupport X ⊆ tsupport φ := tsupport_cirJointPartial_subset (1,0)
  have hYI : tsupport Y ⊆ tsupport φ := tsupport_cirJointPartial_subset (0,1)
  have hXXI : tsupport XX ⊆ tsupport φ := (tsupport_cirJointPartial_subset (1,0)).trans hXI
  have hXYI : tsupport XY ⊆ tsupport φ := (tsupport_cirJointPartial_subset (0,1)).trans hXI
  have hYYI : tsupport YY ⊆ tsupport φ := (tsupport_cirJointPartial_subset (0,1)).trans hYI
  have hdI : tsupport (XX-X) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro z hz
    by_contra hn
    apply hz
    change XX z-X z = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hn (hXXI h)),
      image_eq_zero_of_notMem_tsupport (fun h => hn (hXI h)),sub_zero]
  have h₁ : (∫ z, (XX z-X z)*(z.2/θ) ∂μ) = I (fun z => q z.1*(XX z-X z)*(z.2/θ)) := by
    have he := cirCompensatedGaussianJointLaw_integral_interior hb hν hr v (fun z => (XX z-X z)*(z.2/θ))
      ((tsupport_mul_subset_left.trans hdI).trans hφI)
    exact he.trans (congrArg I (funext fun z => by
      change q z.1*((XX z-X z)*(z.2/θ)) = q z.1*(XX z-X z)*(z.2/θ)
      ring))
  have h₂ : (∫ z, (κ*(θ-z.2))*Y z ∂μ) = I (fun z => q z.1*(κ*(θ-z.2))*Y z) := by
    have he := cirCompensatedGaussianJointLaw_integral_interior hb hν hr v (fun z => (κ*(θ-z.2))*Y z)
      ((tsupport_mul_subset_right.trans hYI).trans hφI)
    exact he.trans (congrArg I (funext fun z => by
      change q z.1*((κ*(θ-z.2))*Y z) = q z.1*(κ*(θ-z.2))*Y z
      ring))
  have h₃ : (∫ z, z.2*YY z ∂μ) = I (fun z => q z.1*z.2*YY z) := by
    have he := cirCompensatedGaussianJointLaw_integral_interior hb hν hr v (fun z => z.2*YY z)
      ((tsupport_mul_subset_right.trans hYYI).trans hφI)
    exact he.trans (congrArg I (funext fun z => by
      change q z.1*(z.2*YY z) = q z.1*z.2*YY z
      ring))
  have h₄ : (∫ z, (J z.1/q z.1)*(z.2/ν)*XY z ∂μ) = I (fun z => J z.1*(z.2/ν)*XY z) := by
    have he := cirCompensatedGaussianJointLaw_integral_interior hb hν hr v (fun z => (J z.1/q z.1)*(z.2/ν)*XY z)
      ((tsupport_mul_subset_right.trans hXYI).trans hφI)
    refine he.trans (congrArg I (funext fun z => ?_))
    change q z.1*((J z.1/q z.1)*(z.2/ν)*XY z) = J z.1*(z.2/ν)*XY z
    field_simp [(hq z.1).ne']
  rw [h₁,h₂,h₃,h₄,← cirCompensatedGaussianProduct_weakEquation ha hb hκ hθ hξ ht hφ hφC hφI]
  exact hasDerivAt_cirCompensatedGaussianJointLaw_expectation ha hb hν hr ht hφ.continuous hφC hφI

end DufetelleMath.MathematicalFinance
