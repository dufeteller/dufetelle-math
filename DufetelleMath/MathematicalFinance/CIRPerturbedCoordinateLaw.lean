/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPricingEvolution
import DufetelleMath.MathematicalFinance.CIRHistoryGenerator

/-! Markov coordinates and the generator of the perturbed evolution after finite histories. -/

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

variable {Q c : Path} {a : ℝ} {n : ℕ}
local notation "Dir" => (cirJointVarianceDirections T n : Type)
variable {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Evo[" h "]" => IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) h a ξ Q c w p e

local notation "Ω" => (Θ → State)
local notation "evalAt[" t "]" => (fun ω : Ω => ω t)
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

open private integral_of_cirTilt from DufetelleMath.MathematicalFinance.CIRHistoryGenerator

include hν hr in
/-- Simultaneous realization of all the positive evolutions by a transition
family on the original state space. For each triple of dates the composition
identity holds off a null set of the starting physical reference. -/
theorem IsCIRPerturbedPricingEvolution.transitionKernels (hT : 0 < T) {Z : ℝ → ℝ → Op} (hq : IsCIRRegularReference ν rate T Q)
    (h : Evo[hT] Z) :
    ∃ K : Θ → Θ → Kernel State State,
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K := by
  have hf := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  have hp (t : Θ) : IsProbabilityMeasure law[Q,t] := (hq.1 t).2.2
  have hac (t : Θ) : law[Q,t] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  have hL (t : Θ) : ∃ L : H →L[ℝ] ℝ, ∀ v : H, Integrable (fun z => v z) law[Q,t] ∧
      L v = ∫ z, v z ∂law[Q,t] := by
    have ht := IsCIRRegularReference.lightTerminal hν hr hq
    let P (j : ℝ) :=
      ∃ L : Lp ℝ 2 (cirEnergyMeasure ν rate j false) →L[ℝ] ℝ,
      ∀ v : Lp ℝ 2 (cirEnergyMeasure ν rate j false), Integrable (fun z => v z) law[Q,t] ∧
        L v = ∫ z, v z ∂law[Q,t]
    refine (congrArg P (Int.cast_zero (R := ℝ))).mp ?_
    have he := ht.choose_spec.choose_spec.2.2 t
    exact ⟨he.choose,he.choose_spec.2⟩
  exact exists_L2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val)
    hac hL (fun s t hst => h.1 s.val t.val hst)
    (fun s => h.2.1 s.val) (fun s t u hst htu => h.2.2.1 _ _ _ hst htu)
    (fun s t hst v => (h.2.2.2 s.val t.val s.property.1 hst t.property.2 v).2.1)

include hν hr in
/-- The law of all coordinate observations starts at the physical product law.
Every marginal is absolutely continuous relative to the product reference at that date. -/
theorem IsCIRPerturbedPricingEvolution.coordinateLaw (hT : 0 < T) {Z : ℝ → ℝ → Op}
    (hq : IsCIRRegularReference ν rate T Q) (h : Evo[hT] Z) :
    ∃ (K : Θ → Θ → Kernel State State) (P : Measure Ω),
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K ∧
      IsProbabilityMeasure P ∧
      HasTransitionLaw (fun t => K start[hT.le] t ∘ₘ law[Q,start[hT.le]]) K P ∧
      P.map evalAt[start[hT.le]] = cirPriceGammaLaw ν rate (Q 0) ∧
      (∀ t : Θ, P.map evalAt[t] ≪ law[Q,t]) ∧ HasCIRHistoryEvolution Q Z P := by
  have hf := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  have hp (t : Θ) : IsProbabilityMeasure law[Q,t] := (hq.1 t).2.2
  have hac (t : Θ) : law[Q,t] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  have ha (t : Θ) : start[hT.le] ≤ t := t.property.1
  obtain ⟨K,hK⟩ := IsCIRPerturbedPricingEvolution.transitionKernels hν hr hT hq h
  obtain ⟨P,hP,hg,hi,hd⟩ := hK.exists_pathLaw ha
  exact ⟨K,P,hK,hP,hg,hi,hd,hK.history_density ha hac
    (fun s t hst => h.1 s.val t.val hst) hg⟩

/-- On each history event of the price and factor, the generator integrated in
time gives the increment of each compact smooth spatial test. -/
def HasCIRPerturbedHistoryGenerator (ν rate a ξ : ℝ) (hT : 0 ≤ T) (c : Path)
    (w p : Θ × ℝ → ℝ) (e : cirFactorDirections T × Dir × Dir) (P : Measure Ω) : Prop :=
  ∀ (B : Θ → Set State), (∀ i, MeasurableSet (B i)) →
    ∀ (I : Finset Θ) (s t : Θ), (∀ i ∈ I, i ≤ s) → s ≤ t →
    ∀ φ : State → ℝ, IsCIRGeneratorTest φ →
      let R := P.restrict {ω | ∀ i ∈ I, ω i ∈ B i}
      let b := fun u => ∫ z, cirPerturbedSpatialGenerator ν rate a ξ c w p e
        (clampTimeInterval hT (s.val+u)) φ z ∂R.map evalAt[clampTimeInterval hT (s.val+u)]
      IntegrableOn b (Ioc 0 (t.val-s.val)) ∧
        (∫ z, φ z ∂R.map evalAt[t]) - (∫ z, φ z ∂R.map evalAt[s]) =
          ∫ u in Ioc 0 (t.val-s.val), b u

include hν hr in
theorem HasCIRHistoryEvolution.perturbedGenerator (hT : 0 < T) {Z : ℝ → ℝ → Op} {P : Measure Ω}
    (hq : IsCIRRegularReference ν rate T Q) (h : Evo[hT] Z)
    (hp : HasCIRHistoryEvolution Q Z P) : HasCIRPerturbedHistoryGenerator ν rate a ξ hT.le c w p e P := by
  have hac (t : Θ) : law[Q,t] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  intro B hB I s t hs hst φ hφ R b
  obtain ⟨v,hv,he,ht⟩ := hp B hB I s hs
  have h₀ (ψ : State → ℝ) : (∫ z, ψ z ∂R.map evalAt[s]) =
      ∫ z, v z * ψ z ∂law[Q,s] := by
    unfold R
    rw [he,integral_of_cirTilt (hac s) v hv]
  have h₁ (r : Θ) (hsr : s ≤ r) (ψ : State → ℝ) :
      (∫ z, ψ z ∂R.map evalAt[r]) = ∫ z, Z s.val r.val v z * ψ z ∂law[Q,r] := by
    unfold R
    rw [ht r hsr,integral_of_cirTilt (hac r) _ (h.1 _ _ hsr v hv)]
  let d (u : ℝ) := ∫ z, Z s.val (s.val+u) v z *
    cirPerturbedSpatialGenerator ν rate a ξ c w p e
        (clampTimeInterval hT.le (s.val+u)) φ z
      ∂cirPriceGammaLaw ν rate (Q (s.val+u))
  have hd : b =ᵐ[volume.restrict (Ioc 0 (t.val-s.val))] d := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t.val-s.val))] with u hu
    have hu' : s.val+u ∈ Icc 0 T := ⟨add_nonneg s.property.1 hu.1.le,
      (le_sub_iff_add_le'.mp hu.2).trans t.property.2⟩
    unfold b
    unfold d
    rw [clampTimeInterval_apply_of_mem hT.le hu']
    exact h₁ ⟨s.val+u,hu'⟩ (le_add_of_nonneg_right hu.1.le) _
  have hg := (h.2.2.2 s.val t.val s.property.1 hst t.property.2 v).2.2 φ hφ
  refine ⟨hg.1.congr hd.symm,?_⟩
  rw [h₁ t hst,h₀,integral_congr_ae hd]
  exact hg.2

end DufetelleMath.MathematicalFinance
