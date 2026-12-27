/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SemiStaticHedge
import DufetelleMath.MathematicalFinance.MarketInformation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FinCases

/-!
# One-fixing markets with put quotes

The admissible models are probability measures on the nonnegative axis,
with the required forward and the observed put bands. Real mixing stays
within this market and gives the linear expectation formulas used in V13.
-/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Optimization

/-- An observed put market in units of payment at the fixing. -/
structure OneFixingMarket (I : Type*) where
  forward : ℝ
  strikes : I → ℝ
  quotes : I → Interval ℝ

namespace OneFixingMarket

variable {I : Type*} (market : OneFixingMarket I)

/-- Admissibility uses the actual probability measure and put expectations. -/
def Admissible (μ : ProbabilityMeasure ℝ) : Prop :=
  (∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) ∧ Integrable (id : ℝ → ℝ) (μ : Measure ℝ) ∧
  (∫ x, x ∂(μ : Measure ℝ)) = market.forward ∧
  ∀ i, (market.quotes i).Contains (∫ x, putPayoff (market.strikes i) x ∂(μ : Measure ℝ))

abbrev Law := {μ : ProbabilityMeasure ℝ // market.Admissible μ}

noncomputable def price (μ : market.Law) (H : ℝ → ℝ) : ℝ := ∫ x, H x ∂(μ.val : Measure ℝ)

noncomputable def putPrice (μ : market.Law) (strike : ℝ) : ℝ := market.price μ (putPayoff strike)

private noncomputable def mixtureMeasure (μ ν : ProbabilityMeasure ℝ) (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • (μ : Measure ℝ) + ENNReal.ofReal b • (ν : Measure ℝ)

private theorem mixtureMeasure_probability (μ ν : ProbabilityMeasure ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (mixtureMeasure μ ν a b) := by
  constructor
  simp [mixtureMeasure, ← ENNReal.ofReal_add ha hb, hab]

private theorem integrable_mixtureMeasure {μ ν : ProbabilityMeasure ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hμ : Integrable f (μ : Measure ℝ)) (hν : Integrable f (ν : Measure ℝ)) :
    Integrable f (mixtureMeasure μ ν a b) :=
  (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hν.smul_measure ENNReal.ofReal_ne_top)

private theorem integral_mixtureMeasure {μ ν : ProbabilityMeasure ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμ : Integrable f (μ : Measure ℝ)) (hν : Integrable f (ν : Measure ℝ)) :
    ∫ x, f x ∂mixtureMeasure μ ν a b =
      a * (∫ x, f x ∂(μ : Measure ℝ)) + b * (∫ x, f x ∂(ν : Measure ℝ)) := by
  unfold mixtureMeasure
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private theorem interval_convex_combination (quote : Interval ℝ) {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : quote.Contains u) (hv : quote.Contains v) :
    quote.Contains (a * u + b * v) := by
  constructor
  · cases h : quote.lower with
    | none => trivial
    | some l =>
      have h₁ : l ≤ u := by simpa [h] using hu.1
      have h₂ : l ≤ v := by simpa [h] using hv.1
      change l ≤ a * u + b * v
      calc
        l = a * l + b * l := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  · cases h : quote.upper with
    | none => trivial
    | some r =>
      have h₁ : u ≤ r := by simpa [h] using hu.2
      have h₂ : v ≤ r := by simpa [h] using hv.2
      change a * u + b * v ≤ r
      calc
        _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
        _ = r := by rw [← add_mul, hab, one_mul]

/-- Every convex mixture of two admissible laws remains an admissible probability law. -/
noncomputable def mix (μ ν : market.Law) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : market.Law := by
  let mixed : ProbabilityMeasure ℝ :=
    ⟨mixtureMeasure μ.val ν.val a b, mixtureMeasure_probability μ.val ν.val ha hb hab⟩
  refine ⟨mixed, ?_, integrable_mixtureMeasure μ.2.2.1 ν.2.2.1, ?_, ?_⟩
  · change ∀ᵐ x ∂mixtureMeasure μ.val ν.val a b, 0 ≤ x
    rw [mixtureMeasure, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure μ.2.1 _, Measure.ae_smul_measure ν.2.1 _⟩
  · change (∫ x, id x ∂mixtureMeasure μ.val ν.val a b) = _
    rw [integral_mixtureMeasure ha hb μ.2.2.1 ν.2.2.1]
    change a * (∫ x, x ∂(μ.val : Measure ℝ)) + b * (∫ x, x ∂(ν.val : Measure ℝ)) = _
    rw [μ.2.2.2.1, ν.2.2.2.1, ← add_mul, hab, one_mul]
  · intro i
    change (market.quotes i).Contains (∫ x, putPayoff (market.strikes i) x
      ∂mixtureMeasure μ.val ν.val a b)
    have hμ : Integrable (putPayoff (market.strikes i)) (μ.val : Measure ℝ) :=
      integrable_putPayoff μ.2.2.1 _
    have hν : Integrable (putPayoff (market.strikes i)) (ν.val : Measure ℝ) :=
      integrable_putPayoff ν.2.2.1 _
    rw [integral_mixtureMeasure ha hb hμ hν]
    exact interval_convex_combination _ ha hb hab (μ.2.2.2.2 i) (ν.2.2.2.2 i)

theorem price_mix (μ ν : market.Law) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {H : ℝ → ℝ} (hμ : Integrable H (μ.val : Measure ℝ)) (hν : Integrable H (ν.val : Measure ℝ)) :
    market.price (market.mix μ ν ha hb hab) H = a * market.price μ H + b * market.price ν H :=
  integral_mixtureMeasure ha hb hμ hν

/-- The attainable candidate-put and target-price vectors are obtained from physical laws. -/
def profiles {J : Type*} (candidate : J → ℝ) (H : ℝ → ℝ) : Set ((J → ℝ) × ℝ) :=
  range fun μ : market.Law => (fun j => market.putPrice μ (candidate j), market.price μ H)

/-- The profiles in the information problem form a convex set because actual law mixtures are admissible. -/
theorem convex_profiles {J : Type*} (candidate : J → ℝ) (H : ℝ → ℝ)
    (hi : ∀ μ : market.Law, Integrable H (μ.val : Measure ℝ)) :
    Convex ℝ (market.profiles candidate H) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  refine ⟨market.mix μ ν ha hb hab, Prod.ext (funext fun j => ?_) ?_⟩
  · exact market.price_mix μ ν ha hb hab (integrable_putPayoff μ.2.2.1 (candidate j))
      (integrable_putPayoff ν.2.2.1 (candidate j))
  · exact market.price_mix μ ν ha hb hab (hi μ) (hi ν)

/-- The state before and at the single fixing. -/
noncomputable def process (t : Fin 2) (x : ℝ) : ℝ := if t = 0 then market.forward else x

/-- Trivial initial information and full observation at the fixing. -/
def filtration : Filtration (Fin 2) (inferInstance : MeasurableSpace ℝ) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' := by
    intro s t hst
    by_cases ht : t = 0
    · have hs : s = 0 := le_antisymm (ht ▸ hst) (Fin.zero_le s)
      simp [ht, hs]
    · simp [ht]
      split
      · exact bot_le
      · rfl
  le' t := by
    split
    · exact bot_le
    · rfl

/-- Every admissible law gives the one-step martingale of the manuscript. -/
theorem martingale (μ : market.Law) :
    Martingale market.process filtration (μ.val : Measure ℝ) := by
  have hadapted : StronglyAdapted filtration market.process := by
    intro t
    fin_cases t
    · change StronglyMeasurable[⊥] (fun _ : ℝ => market.forward)
      exact stronglyMeasurable_const
    · change StronglyMeasurable (id : ℝ → ℝ)
      exact continuous_id.stronglyMeasurable
  have hintegrable : ∀ t, Integrable (market.process t) (μ.val : Measure ℝ) := by
    intro t
    fin_cases t
    · exact integrable_const _
    · exact μ.2.2.1
  refine ⟨hadapted, ?_⟩
  intro s t hst
  fin_cases s <;> fin_cases t
  · exact (condExp_of_stronglyMeasurable (Filtration.le _ _) (hadapted 0) (hintegrable 0)).eventuallyEq
  · change (μ.val : Measure ℝ)[(id : ℝ → ℝ) | ⊥] =ᵐ[(μ.val : Measure ℝ)] fun _ => market.forward
    rw [condExp_bot]
    exact Filter.Eventually.of_forall fun _ => μ.2.2.2.1
  · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hst |>.elim
  · exact (condExp_of_stronglyMeasurable (Filtration.le _ _) (hadapted 1) (hintegrable 1)).eventuallyEq

/-- A measurable payoff bounded on the nonnegative axis is integrable under every admissible law. -/
theorem integrable_of_bounded (μ : market.Law) {H : ℝ → ℝ} (hh : Measurable H) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → |H x| ≤ C) :
    Integrable H (μ.val : Measure ℝ) :=
  (integrable_const C).mono' hh.aestronglyMeasurable
    (μ.2.1.mono fun x hx => by simpa [Real.norm_eq_abs] using hC x hx)

theorem price_bdd (μ : market.Law) {H : ℝ → ℝ} (hh : Measurable H) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → |H x| ≤ C) :
    market.price μ H ∈ Icc (-C) C := by
  have hi := market.integrable_of_bounded μ hh hC
  constructor
  · simpa [price] using integral_mono_ae (integrable_const (-C)) hi
      (μ.2.1.mono fun x hx => (abs_le.mp (hC x hx)).1)
  · simpa [price] using integral_mono_ae hi (integrable_const C)
      (μ.2.1.mono fun x hx => (abs_le.mp (hC x hx)).2)

end OneFixingMarket

end DufetelleMath.MathematicalFinance
