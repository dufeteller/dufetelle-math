/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingForwardIntervals
import DufetelleMath.MathematicalFinance.CIRMovingLocalPositive

/-! Moving analytic branches with physical forward probability laws over a common initial window. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r ν rate ξ b T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (g : CIRMovingMarketData n a ρ a₀ a₁ r)
  (h : CIRMovingMarketData (n+1) a ρ a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "L₀" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)
local notation "L₁" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)

/-- A positive interval with the physical family of jet equations, its uniform
inverse and analytic branches with forward probability laws on every sufficiently short initial segment.
The market parameter is an additive perturbation in the weak market norm. -/
def HasCIRMovingLocalForwardBranch (hs : 2 ≤ n+1) : Prop :=
  letI : L₀ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j false
  letI : L₁ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j true
  ∃ (B : ℝ) (hw : CIRMovingMarketBounds a ρ b ν rate ξ B) (t : Θ),
    0 < t.val ∧ ∃ (ht : t.val ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
      (P : ∀ u : Icc (0:ℝ) t.val, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) u.val),
      IsCIRMovingJetFamily hν hr (g.initial t).surface ((g.initial t).drifts (hw.initial t)) ht P ∧
      HasCIRHigherPhysicalInverse hν hr t.val n P ∧
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ t.val ∧ HasCIRMovingForwardIntervals hν hr (h.initial t) ht (g.initial t) (hw.initial t) hs P τ

theorem HasCIRMovingLocalPositiveBranch.forward (hs : 2 ≤ n+1) (hb : 1 < b)
    (hi : HasCIRMovingLocalPositiveBranch (b:=b) (ξ:=ξ) hν hr g h hs) :
    HasCIRMovingLocalForwardBranch (b:=b) (ξ:=ξ) hν hr g h hs := by
  let _ : L₀ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j false
  let _ : L₁ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j true
  obtain ⟨B,hw,t,ht,ht',P,hP,hphys,τ,hτ,hle,hpos⟩ := hi
  refine ⟨B,hw,t,ht,ht',P,hP,hphys,τ,hτ,hle,?_⟩
  exact HasCIRMovingPositiveIntervals.forward hν hr (h.initial t) ht' (g.initial t)
    (hw.initial t) ht hb hs P hP hpos

end DufetelleMath.MathematicalFinance
