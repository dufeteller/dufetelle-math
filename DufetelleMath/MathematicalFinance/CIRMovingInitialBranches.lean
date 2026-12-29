/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketBranch
import DufetelleMath.MathematicalFinance.CIRInitialBranches

/-! Initial-interval branches for the moving problem with common radii. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ b : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData (n+1) a ρ a₀ a₁ r)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "P₀" => (∀ t : Θ, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) t.val)
local notation "ι[" t "]" => cirMovingInitialInclusion t

/-- The state and relative market radii and the coefficient bounds do not
depend on the final date of the shorter problem. -/
def HasCIRMovingInitialBranches (hs : 2 ≤ n+1) (b : ℝ) (P : P₀) (τ : ℝ) : Prop :=
  ∃ M H R d : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ 0 < R ∧ 0 < d ∧
    ∀ (t : Θ) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRMovingMarketBranch hν hr (h.surface t) ht (t.2.2.trans hT') hs
        (a ∘ ι[t]) (ρ ∘ ι[t]) b M (P t) H R d

theorem HasCIRHigherPhysicalInverse.movingBranches (hT : 0 < T)
    (b : ℝ) (hn : 2 ≤ n) (P : P₀) (hi : HasCIRHigherPhysicalInverse hν hr T n P) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      HasCIRMovingInitialBranches hν hr h hT' (Nat.le_succ_of_le hn) b P τ := by
  obtain ⟨H,hH,hsol⟩ := HasCIRHigherPhysicalInverse.stateSolutionMaps hν hr T n P hi
  obtain ⟨M,hM,hj⟩ := exists_cirMovingSourceJet (ν := ν) (rate := rate) (ξ := ξ) (b := b) hT.le h
  obtain ⟨R,d,ε,τ,hrad,_,hτ,hle,hsmall⟩ := exists_cirMovingBranchWindow hν hr n M hH zero_lt_one hT
  refine ⟨τ,hτ,hle,M,H,R,d,hM,hH,hrad.1.state_pos,hrad.1.market_pos,?_⟩
  intro t ht ht'
  exact cirMovingMarketBranch hν hr (h.surface t) ht (t.2.2.trans hT') hn (Nat.le_succ_of_le hn)
    (HasCIRMovingSourceJet.initial hj t _) (P t) hH hrad (hsol t ht.le) (hsmall t.val ht')

end DufetelleMath.MathematicalFinance
