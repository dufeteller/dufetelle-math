/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedMarketBranch
import DufetelleMath.MathematicalFinance.CIRProbabilityInitialMarkets

/-! Physical calibration and integrability on a family of initial intervals. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

def HasCIRCalibratedInitialMarketBranches (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (stationary : Bool) (τ : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ H r d ε tol : ℝ, 0 ≤ H ∧ 0 < r ∧ 0 < d ∧ 0 < ε ∧ 0 < tol ∧
    ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRCalibratedMarketBranch hν hr ht n a₀ q c hs Q C (P t) H stationary r d ε tol p ξ

theorem HasCIRProbabilityInitialMarketBranches.calibrated (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (stationary : Bool) (τ : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ)
    (hp : ∀ t : I, IsCIRRegularReference ν rate t.val p)
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ t x, |c 0 t x| ≤ L)
    (h : HasCIRProbabilityInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ p) :
    HasCIRCalibratedInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ p ξ := by
  obtain ⟨H,r,d,ε,tol,hH,hr',hd,hε,htol,hsol⟩ := h
  refine ⟨H,r,d,ε,tol,hH,hr',hd,hε,htol,?_⟩
  intro t ht ht'
  exact HasCIRProbabilityMarketBranch.calibrated hν hr ht n a₀ q c hs Q C (P t) H stationary
    r d ε tol p ξ (hp t) hc (hsol t ht ht')

end DufetelleMath.MathematicalFinance
