/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInitialBranches

/-! Analytic normalized source branches under the two reference hypotheses. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- For the fixed point at the compensated reference, no shrinkage of the
time horizon is needed. The variance cutoff does not depend on the order. -/
theorem cirCompensatedGaussian_physicalSourceBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianHigherPhysicalInverseCap hb.le hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ HasCIRInitialBranches hν hr n (Nat.le_succ_of_le hn) a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ := by
  intro inst₀ inst₁
  obtain ⟨Q,C,hQ,hC,hs⟩ := cirCompensatedGaussian_referenceSources hν hr ha.le hb.le n hn
  have hi := cirCompensatedGaussian_higherPhysicalInverse ha hb hν hr hξ ha₀ T₀ n
  exact ⟨Q,C,hQ,hC,HasCIRHigherPhysicalInverse.compensatedBranches hν hr n
    (Nat.le_succ_of_le hn) a _ _ Q C _ hi (fun ht => hs hT₀.le ht)⟩

/-- At the stationary reference with pointwise continuous correlation in time,
the physical source fixed point is analytic and locally unique up to a positive
time. The same cutoff is used for every price order. -/
theorem cirPointwiseStationary_physicalSourceBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRInitialBranches hν hr (s-1) (by omega) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ := by
  intro inst₀ inst₁
  have hi := cirPointwiseStationary_higherPhysicalInverse ha hb hν hr hξ hr₀ hr₁ ρ ht hρb
    ha₀ s hs hM hρ hρB
  have he : s-1+1 = s := by omega
  have hx := HasCIRHigherPhysicalInverse.stationaryBranches hν hr hT₀ ρ a ξ hb.le ht (s-1)
    (by omega) hM (by rw [he]; exact hρ) (by rw [he]; exact hρB) _ hi
  simpa only [he] using hx

end DufetelleMath.MathematicalFinance
