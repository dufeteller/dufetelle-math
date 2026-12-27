/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedCoordinateLaw
import DufetelleMath.MathematicalFinance.CIRUniformFactorFourth

/-! Continuity of the one-time densities and a uniform fourth moment for the perturbed factor. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T ξ : ℝ}
local notation "μ₀" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ₀ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)
local notation "Ω" => (Θ → State)
local notation "evalAt[" t "]" => (fun ω : Ω => ω t)
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

open private hasContinuousSquareDensity_mul from DufetelleMath.MathematicalFinance.CIRUniformFactorFourth

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {a : ℝ} {n : ℕ}
    {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}

/-- The empty history yields all one-time marginals from the same initial vector. -/
theorem HasCIRHistoryEvolution.perturbedSquareDensity (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
    {Q c : Path} {Z : ℝ → ℝ → Op} {P : Measure Ω}
    (hq : IsCIRRegularReference ν rate T Q) (h : IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c w p e Z)
    (hp : HasCIRHistoryEvolution Q Z P) :
    HasContinuousSquareDensity μ₀ (fun t : Θ => P.map evalAt[t]) := by
  obtain ⟨v,hv,_,ht⟩ := hp (fun _ => univ) (fun _ => MeasurableSet.univ) ∅ start[hT.le] (by simp)
  let u (t : Θ) : H := Z 0 t.val v
  have hm (t : Θ) : P.map evalAt[t] =
      (law[Q,t]).withDensity (fun z => ENNReal.ofReal (u t z)) := by
    simpa using ht t (show start[hT.le] ≤ t from t.property.1)
  have hc : ContinuousOn (fun t => Z 0 t v) (Icc 0 T) := by
    simpa only [zero_add, sub_zero] using (h.2.2.2 0 T le_rfl hT.le le_rfl v).1
  have hu : Continuous u := continuousOn_iff_continuous_domRestrict.mp hc
  obtain ⟨B,hB,hb⟩ := hq.2.2.2
  let a (t : Θ) (z : State) := Q t.val z.1 / cirPriceBandWeight 0 z.1
  have ha (t : Θ) : Continuous (a t) := (hq.2.1 t).comp continuous_fst
  have ha₀ (t : Θ) (z : State) : 0 ≤ a t z :=
    div_nonneg ((hq.1 t).2.1 z.1) (cirPriceBandWeight_pos 0 z.1).le
  have he : (fun t : Θ => P.map evalAt[t]) = fun t : Θ =>
      ((μ₀).withDensity (ENNReal.ofReal ∘ a t)).withDensity (ENNReal.ofReal ∘ u t) := by
    funext t
    rw [hm t,cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    rfl
  rw [he]
  exact hasContinuousSquareDensity_mul a ha (fun z => hq.2.2.1 z.1)
    hB (fun t z => hb t z.1) ha₀ u hu (fun t => h.1 0 t.val t.property.1 v hv)

/-- A uniform bound for the fourth power of one plus the absolute factor. -/
theorem HasCIRHistoryEvolution.perturbedFactorFourth (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
    {Q c : Path} {Z : ℝ → ℝ → Op} {P : Measure Ω}
    (hq : IsCIRRegularReference ν rate T Q) (h : IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c w p e Z)
    (hp : HasCIRHistoryEvolution Q Z P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Θ, Integrable (fun ω => (1 + |(ω t).2|)^4) P ∧
      (∫ ω, (1 + |(ω t).2|)^4 ∂P) ≤ M := by
  let F (z : State) := (1 + |z.2|)^4
  have hF : MemLp F 2 μ₀ := by
    have q := memLp_cirLightFactorPower hν hr 0
    refine (((((q 0).add ((q 1).const_mul 4)).add ((q 2).const_mul 6)).add
      ((q 3).const_mul 4)).add (q 4)).ae_eq ?_
    exact ae_of_all _ fun z => by simp only [Pi.add_apply,F]; ring
  have hFm : Measurable F := by unfold F; fun_prop
  obtain ⟨hi,hc⟩ := (hp.perturbedSquareDensity hν hr hT hq h).integral hF
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro t
  have he := (measurable_pi_apply t).aemeasurable (μ := P)
  refine ⟨(integrable_map_measure hFm.aestronglyMeasurable he).mp (hi t),?_⟩
  change (∫ ω, F (ω t) ∂P) ≤ max 0 M
  rw [← integral_map he hFm.aestronglyMeasurable]
  exact ((le_abs_self _).trans (hM t (mem_univ t))).trans (le_max_right _ _)

end DufetelleMath.MathematicalFinance
