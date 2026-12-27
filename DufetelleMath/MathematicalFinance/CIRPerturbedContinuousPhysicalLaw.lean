/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ContinuousPathLift
import DufetelleMath.MathematicalFinance.CIRPerturbedFourthProjection
import DufetelleMath.MathematicalFinance.CIRPerturbedFactorFourth

/-! A probability law on continuous paths for the perturbed pricing evolution. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

variable {ν rate T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {α : ℝ} {c : ℝ → ℝ → ℝ} {n : ℕ}
variable {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
variable {Q : Path}

local notation "Ω" => (Θ → State)
local notation "evalAt[" t "]" => (fun ω : Ω => ω t)
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

local notation "Traj" => ContinuousMap (↥Θ) State

include hν hr in

/-- The continuous realization preserves the whole coordinate law. The proof
uses the common fourth moment of the factor for both projections. -/
theorem HasCIRHistoryEvolution.perturbedContinuousLaw (hT : 0 < T) {Z : ℝ → ℝ → Op}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hq : IsCIRRegularReference ν rate T Q)
    (h : IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT α ξ Q c w p e Z)
    (hp : HasCIRHistoryEvolution Q Z P)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p) :
    ∃ R : Measure Traj, IsProbabilityMeasure R ∧ R.map (fun f : Traj => (f : Ω)) = P := by
  obtain ⟨D,hD,hy⟩ := hp.perturbedFactorFourth hν hr hT hq h
  have hg := hp.perturbedGenerator hν hr hT hq h
  obtain ⟨X,hX,hm⟩ := hg.continuous_projection hT hD hy hc₀ hw hp₀ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨Y,hY,hn⟩ := hg.continuous_projection hT hD hy hc₀ hw hp₀ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine exists_continuous_lift_of_modification (fun t ω => (X t ω,Y t ω))
    (fun ω => (hX ω).prodMk (hY ω)) fun t => ⟨(hm t).1.prodMk (hn t).1,?_⟩
  exact ((hm t).2.and (hn t).2).mono fun ω hω => Prod.ext hω.1 hω.2

include hν hr in
/-- The probability on continuous trajectories starts from the given product law
and realizes all Markov transitions and all finite-history generator identities. -/
theorem IsCIRPerturbedPricingEvolution.continuousPathLaw (hT : 0 < T) {Z : ℝ → ℝ → Op}
    (hq : IsCIRRegularReference ν rate T Q)
    (h : IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT α ξ Q c w p e Z)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p) :
    ∃ (K : Θ → Θ → Kernel State State) (R : Measure Traj),
      let P := R.map (fun f : Traj => (f : Ω))
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K ∧
      IsProbabilityMeasure R ∧
      HasTransitionLaw (fun t => K start[hT.le] t ∘ₘ law[Q,start[hT.le]]) K P ∧
      P.map evalAt[start[hT.le]] = cirPriceGammaLaw ν rate (Q 0) ∧
      (∀ t : Θ, P.map evalAt[t] ≪ law[Q,t]) ∧ HasCIRHistoryEvolution Q Z P ∧
      HasCIRPerturbedHistoryGenerator ν rate α ξ hT.le c w p e P := by
  obtain ⟨K,P,hK,hP,hg,hi,hd,hp⟩ := h.coordinateLaw hν hr hT hq
  obtain ⟨R,hR,he⟩ := hp.perturbedContinuousLaw hν hr hT hq h hc₀ hw hp₀
  refine ⟨K,R,?_⟩
  dsimp only
  rw [he]
  exact ⟨hK,hR,hg,hi,hd,hp,hp.perturbedGenerator hν hr hT hq h⟩

end DufetelleMath.MathematicalFinance
