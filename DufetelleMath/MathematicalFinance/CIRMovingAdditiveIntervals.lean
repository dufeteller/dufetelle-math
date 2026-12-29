/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingAdditiveMarket
import DufetelleMath.MathematicalFinance.CIRMovingInitialBranches

/-! Uniform analytic branches for additive perturbations in the weak market norm. -/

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

/-- One positive radius for the additive perturbation on all shorter intervals. -/
def HasCIRMovingAdditiveIntervals (hs : 2 ≤ n+1) (b : ℝ) (P : P₀) (τ : ℝ) : Prop :=
  ∃ M H R d K ε : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ 0 < R ∧ 0 < d ∧ 0 ≤ K ∧ 0 < ε ∧
    ∀ (t : Θ) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRMovingAdditiveMarket hν hr (h.surface t) ht (t.2.2.trans hT') hs
        (a ∘ ι[t]) (ρ ∘ ι[t]) b M (P t) H (cirMovingMarketAlgebraBudget t.val (n+1) K) R d ε

theorem HasCIRMovingInitialBranches.additive (hs : 2 ≤ n+1) (P : P₀) {τ b : ℝ}
    (hf : HasCIRUniformPricePath (n+2) a)
    (hi : HasCIRMovingInitialBranches hν hr h hT' hs b P τ) :
    HasCIRMovingAdditiveIntervals hν hr h hT' hs b P τ := by
  obtain ⟨M,H,R,d,hM,hH,hR,hd,hi'⟩ := hi
  obtain ⟨K,hK,hm⟩ := exists_cirMovingUniformEmbedding hs hf h.positive (fun t x => (h.bounds t x).1)
  obtain ⟨ε,hε,he⟩ := exists_cirMovingAdditiveRadius (T₀ := T) (n+1) hK hd
  refine ⟨M,H,R,d,K,ε,hM,hH,hR,hd,hK,hε,?_⟩
  intro t ht ht'
  let i : C(Icc (0:ℝ) t.val,Θ) := ⟨ι[t],continuous_subtype_val.subtype_mk _⟩
  exact HasCIRMovingMarketBranch.additive hν hr (h.surface t) ht (t.2.2.trans hT') hs
    (P t) hε (he t.val t.2.2) (hm ht.le i) (hi' t ht ht')

end DufetelleMath.MathematicalFinance
