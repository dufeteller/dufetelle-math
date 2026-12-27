/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveMarketBranch
import DufetelleMath.MathematicalFinance.CIRSmallMarketFamilies

/-! Common radii for nonnegative two-weight solutions on initial intervals. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T₀ a₀ b ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- The time cutoff, all branch radii and the scalar tolerance work for
the whole family of initial intervals. Positivity holds at both weights,
at every date and in every band for the original analytic solution. -/
def HasCIRPositiveInitialMarketBranches (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (P : P₀) (stationary : Bool) (τ : ℝ) : Prop :=
  ∃ H r d ε tol : ℝ, 0 ≤ H ∧ 0 < r ∧ 0 < d ∧ 0 < ε ∧ 0 < tol ∧
    ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRPositiveMarketBranch hν hr ht n a₀ q c hs Q C (P t) H stationary r d ε tol

theorem HasCIRSmallInitialMarketBranches.positive (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B)
    (Q C : ℝ) (P : P₀) (stationary : Bool) (τ ξ : ℝ) {κ β δ : ℝ}
    (hjet : ∀ t : I, IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) q (n+1) Q ∧
      IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : ∀ (t : I), HasCIRLightReference hν hr ξ ((0 : ℤ) : ℝ) a₀ q c κ β stationary (P t 0))
    (he : 0 < δ) (htol : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a₀ Q C κ δ)
    (hsol : HasCIRSmallInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ (cirIncrementJetTolerance δ)) :
    HasCIRPositiveInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ := by
  obtain ⟨H,r,d,ε,γ,hH,hr',hd,hε,hrad,hi,h⟩ := hsol
  refine ⟨H,r,d,ε,cirIncrementJetTolerance δ,hH,hr',hd,hε,cirIncrementJetTolerance_pos he,?_⟩
  intro t ht ht'
  have h₀ := h t ht ht'
  exact HasCIRReferenceMarketBranch.positive hν hr ht n a₀ q c hs ξ stationary (P t) H r d ε γ
    (hjet t).1 (hjet t).2 hκ hβ (hrf t) he htol h₀.1 hrad hi h₀.2

end DufetelleMath.MathematicalFinance
