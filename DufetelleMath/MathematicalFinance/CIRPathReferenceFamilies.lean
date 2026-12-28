/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingReferenceFamilies
import DufetelleMath.MathematicalFinance.CIRCovarianceValueBounds
import DufetelleMath.MathematicalFinance.CIRObservedPathBranch

/-! Regularity of both reference covariances for continuous realizations. -/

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

private theorem path_reference {Q : ℝ → ℝ → ℝ} {q c r : I → ℝ → ℝ}
    {incl : Icc (0 : ℝ) T.val → I}
    (h : HasCIRPricingReference ν rate Q q c r incl)
    (hq : IsCIRRegularReference ν rate T.val Q)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : I, ∀ x, |c t x| ≤ B) :
    HasCIRPathReference ν rate Q c incl := by
  obtain ⟨_,_,_,_,hc⟩ := h
  obtain ⟨B,_,hB⟩ := hb
  exact ⟨hq,fun t => (hc t).1,B,fun t x => hB (incl t) x⟩

include hT in
theorem cirCompensatedGaussian_pathReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) (hT₀ : 0 < T₀) :
    HasCIRPathReference ν rate (cirGaussianCompensatedPriceDensityAt a b)
      (fun z : I => cirGaussianCovarianceJet ha.le hb.le hT₀.le ν 0 z.val)
      (initialIntervalTimeInclusion T.prop.2) := by
  have href := cirCompensatedGaussian_pricingReference T hT ha hb hν hr hξ ha₀ hT₀
  obtain ⟨B,hB,h⟩ := (cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀.le ν).2
  exact path_reference T href (isCIRRegularReference_gaussian hν hr T.val ha hb.le)
    ⟨B,hB,fun t x => h t.val x⟩

include hT in
theorem cirPointwiseStationary_pathReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRPathReference ν rate (fun _ => cirStationaryPriceDensity b)
      (fun z : I => cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ 0 z.val)
      (initialIntervalTimeInclusion T.prop.2) := by
  have href := cirPointwiseStationary_pricingReference T hT ha hb hν hr hξ hr₀ hr₁ hT₀ ρ hρb
    ha₀ s hρ hρB
  obtain ⟨B,hB,h⟩ := (cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀.le ρ ht s hM hρ hρB).2
  exact path_reference T href (isCIRRegularReference_stationary hν hr T.val hb.le)
    ⟨B,hB,fun t x => h t.val x⟩

end DufetelleMath.MathematicalFinance
