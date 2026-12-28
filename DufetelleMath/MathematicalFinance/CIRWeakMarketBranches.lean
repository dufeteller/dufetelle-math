/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMarketBranch
import DufetelleMath.MathematicalFinance.CIRPhysicalSourceBranches

/-! Initial-interval branches for the two reference families. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

section

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- The time cutoff and the three radii are common to every shorter positive
initial interval of the original reference. -/
def HasCIRInitialMarketBranches (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (P : P₀) (stationary : Bool) (τ : ℝ) : Prop :=
  ∃ H r d ε : ℝ, 0 ≤ H ∧ 0 < r ∧ 0 < d ∧ 0 < ε ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRReferenceMarketBranch hν hr ht n hs a₀ q c Q C (P t) H stationary r d ε

theorem HasCIRInitialBranches.weakMarket (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (P : P₀) (stationary : Bool) (τ : ℝ)
    (h : HasCIRInitialBranches hν hr n hs a₀ q c Q C P stationary τ) :
    HasCIRInitialMarketBranches hν hr n hs a₀ q c Q C P stationary τ := by
  obtain ⟨H,r,d,hH,hr',hd,h⟩ := h
  obtain ⟨ε,he,hsmall⟩ := exists_cirWeakMarketRadius (T₀ := T₀) (n+1) hd
  exact ⟨H,r,d,ε,hH,hr',hd,he,fun t ht hτ =>
    HasCIRReferenceBranch.weakMarket hν hr ht n hs a₀ q c Q C (P t) H stationary r d ε
      he (hsmall t.val t.prop.2) (h t ht hτ)⟩

end

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- For the fixed point at the compensated reference, no shrinkage of the
time horizon is needed. The variance cutoff does not depend on the order. -/
theorem cirCompensatedGaussian_weakMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianHigherPhysicalInverseCap hb.le hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ HasCIRInitialMarketBranches hν hr n (Nat.le_succ_of_le hn) a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ := by
  intro inst₀ inst₁
  obtain ⟨Q,C,hQ,hC,h⟩ := cirCompensatedGaussian_physicalSourceBranch ha hb hν hr hξ ha₀ hT₀ n hn
  exact ⟨Q,C,hQ,hC,HasCIRInitialBranches.weakMarket hν hr n (Nat.le_succ_of_le hn) a
    _ _ Q C _ false T₀ h⟩

/-- At the stationary reference with pointwise continuous correlation in time,
the physical source fixed point is analytic and locally unique up to a positive
time. The same cutoff is used for every price order. -/
theorem cirPointwiseStationary_weakMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRInitialMarketBranches hν hr (s-1) (by omega) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ := by
  intro inst₀ inst₁
  obtain ⟨τ,hτ,hle,h⟩ := cirPointwiseStationary_physicalSourceBranch ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  exact ⟨τ,hτ,hle,HasCIRInitialBranches.weakMarket hν hr (s-1) (by omega) a _ _ _ _ _ true τ h⟩

end DufetelleMath.MathematicalFinance
