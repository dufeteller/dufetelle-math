/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingIncrementIntervals
import DufetelleMath.MathematicalFinance.CIRMovingLocalPositive

/-! Physical inverse, realized branch and analytic increment selection. -/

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
inverse and positive analytic branches on every sufficiently short initial segment.
The market parameter is an additive perturbation in the weak market norm. -/
def HasCIRMovingLocalIncrementBranch (hs : 2 ≤ n+1) : Prop :=
  letI : L₀ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j false
  letI : L₁ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j true
  ∃ (B : ℝ) (hw : CIRMovingMarketBounds a ρ b ν rate ξ B) (t : Θ),
    0 < t.val ∧ ∃ (ht : t.val ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
      (P : ∀ u : Icc (0:ℝ) t.val, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) u.val),
      IsCIRMovingJetFamily hν hr (g.initial t).surface ((g.initial t).drifts (hw.initial t)) ht P ∧
      HasCIRHigherPhysicalInverse hν hr t.val n P ∧
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ t.val ∧ HasCIRMovingIncrementIntervals hν hr (h.initial t) ht (g.initial t) (hw.initial t) hs P τ

theorem HasCIRMovingLocalRelativeBranch.increments (hn : 2 ≤ n) (hξ : 0 < ξ) (hb : 1 < b)
    (hf : HasCIRUniformPricePath (n+2) a)
    (hi : HasCIRMovingLocalRelativeBranch (b:=b) (ξ:=ξ) hν hr g h (Nat.le_succ_of_le hn)) :
    HasCIRMovingLocalIncrementBranch (b:=b) (ξ:=ξ) hν hr g h (Nat.le_succ_of_le hn) := by
  let _ : L₀ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j false
  let _ : L₁ := fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j true
  obtain ⟨B,hw,t,ht,ht',P,hP,hphys,_⟩ := hi
  let i : C(Icc (0:ℝ) t.val,Θ) := ⟨cirMovingInitialInclusion t,continuous_subtype_val.subtype_mk _⟩
  refine ⟨B,hw,t,ht,ht',P,hP,hphys,?_⟩
  exact HasCIRHigherPhysicalInverse.movingIncrements hν hr (h.initial t) ht' ht hξ
    (g.initial t) (hw.initial t) hb hn P hP (hf.restrict i) hphys

end DufetelleMath.MathematicalFinance
