/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalSourceBranch
import DufetelleMath.MathematicalFinance.CIRPointwisePhysicalInverse
import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverse

/-! Initial-interval branches for the two reference families. -/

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

/-- The time cutoff and the two radii are common to every shorter positive
initial interval of the original reference. -/
def HasCIRInitialBranches (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (P : P₀) (stationary : Bool) (τ : ℝ) : Prop :=
  ∃ H r d : ℝ, 0 ≤ H ∧ 0 < r ∧ 0 < d ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRReferenceBranch hν hr ht n hs a₀ q c Q C (P t) H stationary r d

/-- With the pure center defect set to zero, there is no further restriction
on the horizon in the normalized source fixed point. -/
theorem HasCIRHigherPhysicalInverse.compensatedBranches
    (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (hi : HasCIRHigherPhysicalInverse hν hr T₀ n P)
    (hsources : ∀ {T : ℝ} (ht : 0 ≤ T), HasCIRReferenceSources hν hr ht n a₀ q c Q C) :
    HasCIRInitialBranches hν hr n hs a₀ q c Q C P false T₀ := by
  obtain ⟨H,hH,hsol⟩ := HasCIRHigherPhysicalInverse.stateSolutionMaps hν hr T₀ n P hi
  obtain ⟨r,d,ε,hrad,_⟩ := exists_cirPhysicalBranchRadius hν hr n a₀ Q C hH zero_lt_one
  refine ⟨H,r,d,hH,hrad.1.state_pos,hrad.1.market_pos,?_⟩
  intro t ht _
  exact HasCIRReferenceSources.branch hν hr ht n hs a₀ q c Q C (P t) H false r d ε
    (hsources ht.le) hrad (hsol t ht.le) (fun h => False.elim (Bool.false_ne_true h))

variable (hT₀ : 0 < T₀) (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ)

/-- The stationary center has norm at most a fixed constant times the square root
of the duration. Thus the same state and market radii work up to a positive time. -/
theorem HasCIRHigherPhysicalInverse.stationaryBranches (a₀ ξ : ℝ) (hb : 1 ≤ b)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (n : ℕ) (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < n+1+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ n+1+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M)
    (P : P₀) (hi : HasCIRHigherPhysicalInverse hν hr T₀ n P) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRInitialBranches hν hr n (Nat.le_succ_of_le hn) a₀
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a₀ ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b (n+1)) (|ξ * Real.sqrt (a₀ * rate / ν)| * M) P true τ := by
  let Q := cirStationaryPriceScoreJetBound b (n+1)
  let C := |ξ * Real.sqrt (a₀ * rate / ν)| * M
  obtain ⟨H,hH,hsol⟩ := HasCIRHigherPhysicalInverse.stateSolutionMaps hν hr T₀ n P hi
  obtain ⟨r,d,ε,hrad,_⟩ := exists_cirPhysicalBranchRadius hν hr n a₀ Q C hH zero_lt_one
  obtain ⟨τ,hτ,hle,hsmall⟩ := exists_cirShortDuration hT₀ hH
    (cirStationaryPureCenterBudget_nonneg hν hr a₀ ξ b n M) hrad.1.forcing_pos
  refine ⟨τ,hτ,hle,H,r,d,hH,hrad.1.state_pos,hrad.1.market_pos,?_⟩
  intro t ht' hτ'
  have hs := Nat.le_succ_of_le hn
  refine HasCIRReferenceSources.branch hν hr ht' n hs a₀ _ _ Q C (P t) H true r d ε
    (cirPointwiseStationary_referenceSources hν hr ht'.le hb hT₀.le ρ ht n hn hM hρ hρB)
    hrad (hsol t ht'.le) ?_
  intro _ y hy
  have hz := cirScalarPriceTimeAlgebra_one_center ht' n hs
  exact (mul_le_mul_of_nonneg_left
    (hz.norm_stationaryPureSource_le hν hr a₀ ξ hb hT₀.le ρ ht n hM hρ hρB hy) hH).trans
    (hsmall t.val hτ')

end DufetelleMath.MathematicalFinance
