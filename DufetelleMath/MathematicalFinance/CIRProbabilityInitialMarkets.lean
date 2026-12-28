/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityMarketBranch
import DufetelleMath.MathematicalFinance.CIRPositiveInitialMarkets

/-! Probability curves with uniform market parameters on initial intervals. -/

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

def HasCIRProbabilityInitialMarketBranches (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (stationary : Bool) (τ : ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∃ H r d ε tol : ℝ, 0 ≤ H ∧ 0 < r ∧ 0 < d ∧ 0 < ε ∧ 0 < tol ∧
    ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRProbabilityMarketBranch hν hr ht n a₀ q c hs Q C (P t) H stationary r d ε tol p

theorem HasCIRPositiveInitialMarketBranches.probability (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (stationary : Bool) (τ : ℝ) (p : ℝ → ℝ → ℝ)
    (hp : ∀ t : I, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : ∀ (t : I) (ht : 0 < t.val), HasCIRMassBalance (ν := ν) (rate := rate) ht ((0 : ℤ) : ℝ) p (P t 0))
    (h : HasCIRPositiveInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ) :
    HasCIRProbabilityInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ p := by
  obtain ⟨H,r,d,ε,tol,hH,hr',hd,hε,htol,hsol⟩ := h
  refine ⟨H,r,d,ε,tol,hH,hr',hd,hε,htol,?_⟩
  intro t ht ht'
  exact HasCIRPositiveMarketBranch.probability hν hr ht n a₀ q c hs Q C (P t) H stationary
    r d ε tol p (fun u => hp ⟨u.val,u.property.1,u.property.2.trans t.property.2⟩)
      (hbal t ht) (hsol t ht ht')

end DufetelleMath.MathematicalFinance
