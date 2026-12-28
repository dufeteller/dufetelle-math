/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MixedPriceJetFluxBudget

/-! Almost-everywhere physical representatives of the mixed light and heavy Leibniz flux sums. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {Time Band H : Type*} [MeasurableSpace Time] {τ : Measure Time}
  [TopologicalSpace Band] [CompactSpace Band] [MeasurableSpace Band] [BorelSpace Band]
  {μ : Measure Band} [IsFiniteMeasure μ] [NormedAddCommGroup H] [NormedSpace ℝ H]

local notation "U" => (Lp (Lp H 2 μ) 2 τ : Type _)
local notation "A" => (Lp C(Band,ℝ) ⊤ τ : Type _)
local notation "R₂" => (Lp (Lp ℝ 2 μ) 2 τ : Type _)
local notation "R∞" => (Lp (Lp ℝ 2 μ) ⊤ τ : Type _)
local notation "V₂" => (Lp C(Band,H) 2 τ : Type _)
local notation "V∞" => (Lp C(Band,H) ⊤ τ : Type _)

private theorem ae_ae_bochnerScalarBand (b : A) (u : U) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, bochnerBilinearMixed continuousBandScalarMul b u t x = b t x • u t x := by
  filter_upwards [bochnerBilinearMixed_ae continuousBandScalarMul b u] with t ht
  rw [ht]
  exact continuousBandScalarMul_ae (b t) (u t)

omit [TopologicalSpace Band] [CompactSpace Band] [BorelSpace Band] [IsFiniteMeasure μ] [NormedSpace ℝ H] in
private theorem ae_ae_lp_two_sum {ι : Type*} (f : ι → U) (s : Finset ι) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, (∑ i ∈ s, f i) t x = ∑ i ∈ s, f i t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (Lp H 2 μ) 2 τ] with t ht
    have h : (0 : U) t = 0 := ht
    rw [h]
    exact Lp.coeFn_zero H 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j),ih] with t ht hs
    change (f i+∑ j ∈ s, f j) t = f i t+(∑ j ∈ s, f j) t at ht
    rw [ht]
    filter_upwards [Lp.coeFn_add (f i t) ((∑ j ∈ s, f j) t),hs] with x hx hS
    change _ = _ at hx
    exact hx.trans (congrArg (fun y : H => f i t x+y) hS)

omit [TopologicalSpace Band] [CompactSpace Band] [BorelSpace Band] [IsFiniteMeasure μ] in
private theorem ae_ae_lp_two_smul (c : ℝ) (u : U) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, (c • u) t x = c • u t x := by
  filter_upwards [Lp.coeFn_smul c u] with t ht
  change (c • u) t = c • u t at ht
  rw [ht]
  exact Lp.coeFn_smul c (u t)

omit [TopologicalSpace Band] [CompactSpace Band] [BorelSpace Band] [IsFiniteMeasure μ] in
private theorem ae_ae_leibniz_flux_value (k : ℕ) (f : ℕ → U) (F : ℕ → Time → Band → H)
    (h : ∀ d ∈ Finset.range (k+1), ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, f d t x = F d t x) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, (∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • f d) t x =
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • F d t x := by
  let s := Finset.range (k+1)
  have he : ∀ᵐ t ∂τ, ∀ d ∈ s, ∀ᵐ x ∂μ, ((k.choose d : ℝ) • f d) t x = (k.choose d : ℝ) • F d t x := by
    apply (eventually_all_finset s).mpr
    intro d hd
    filter_upwards [ae_ae_lp_two_smul (k.choose d : ℝ) (f d),h d hd] with t hs ht
    filter_upwards [hs,ht] with x hx hx'
    exact hx.trans (congrArg ((k.choose d : ℝ) • ·) hx')
  filter_upwards [ae_ae_lp_two_sum (fun d => (k.choose d : ℝ) • f d) s,he] with t ht h₁
  filter_upwards [ht,(eventually_all_finset s).mpr h₁] with x hx h₂
  exact hx.trans (Finset.sum_congr rfl h₂)

variable [SecondCountableTopology Band]

/-- Only low scalar orders need a bounded representative. At the top two light orders
the continuous fibre is needed only for the complementary state derivatives. -/
theorem ae_ae_lightMixedPriceFluxJet_of_range (s k : ℕ) (b : ℕ → A) (u : ℕ → U)
    (b₂ : ℕ → R₂) (uTop : ℕ → V∞) (F : ℕ → Time → Band → ℝ) (G : ℕ → Time → Band → H)
    (hB : ∀ d < s, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b d t x = F d t x)
    (hU : ∀ d ≤ k, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, u d t x = G d t x)
    (hB₂ : ∀ d ≤ k, s ≤ d → ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b₂ d t x = F d t x)
    (hUTop : ∀ d, s+d ≤ k → ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, uTop d t x = G d t x) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, lightMixedPriceFluxJet s k b u b₂ uTop t x =
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • (F d t x • G (k-d) t x) := by
  unfold lightMixedPriceFluxJet
  apply ae_ae_leibniz_flux_value
  intro d hdk
  have dle : d ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hdk)
  by_cases hd : d < s
  · simp only [ite_eq_left hd]
    filter_upwards [ae_ae_bochnerScalarBand (b d) (u (k-d)),hB d hd,hU (k-d) (Nat.sub_le _ _)] with t ht hb hu
    filter_upwards [ht,hb,hu] with x hx hb' hu'
    exact hx.trans (congrArg₂ (· • ·) hb' hu')
  · simp only [ite_eq_right hd]
    filter_upwards [bochnerBilinearMixed_ae continuousBandVectorMul (uTop (k-d)) (b₂ d),
      hB₂ d dle (not_lt.mp hd),hUTop (k-d) (by omega)] with t ht hb hu
    rw [ht]
    filter_upwards [continuousBandVectorMul_ae (uTop (k-d) t) (b₂ d t),hb,hu] with x hx hb' hu'
    exact hx.trans (congrArg₂ (· • ·) hb' hu')

/-- The light-weight mixed-norm sum represents the physical scalar-times-fibre
Leibniz sum when the two norms use representatives of the same fields. -/
theorem ae_ae_lightMixedPriceFluxJet (s k : ℕ) (b : ℕ → A) (u : ℕ → U)
    (b₂ : ℕ → R₂) (uTop : ℕ → V∞) (F : ℕ → Time → Band → ℝ) (G : ℕ → Time → Band → H)
    (hB : ∀ d, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b d t x = F d t x)
    (hU : ∀ d, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, u d t x = G d t x)
    (hB₂ : ∀ d, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b₂ d t x = F d t x)
    (hUTop : ∀ d, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, uTop d t x = G d t x) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, lightMixedPriceFluxJet s k b u b₂ uTop t x =
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • (F d t x • G (k-d) t x) :=
  ae_ae_lightMixedPriceFluxJet_of_range s k b u b₂ uTop F G
    (fun d _ => hB d) (fun d _ => hU d) (fun d _ _ => hB₂ d) (fun d _ => hUTop d)

/-- At the heavy level only scalar orders strictly below s require a uniform representative. -/
theorem ae_ae_heavyMixedPriceFluxJet_of_range {s k : ℕ} (hk : k ≤ s) (b : ℕ → A) (u : ℕ → U)
    (b₂ : R∞) (u₂ : V₂) (F : ℕ → Time → Band → ℝ) (G : ℕ → Time → Band → H)
    (hB : ∀ d < s, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b d t x = F d t x)
    (hU : ∀ d ≤ k, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, u d t x = G d t x)
    (hB₂ : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b₂ t x = F s t x)
    (hU₂ : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, u₂ t x = G 0 t x) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, heavyMixedPriceFluxJet s k b u b₂ u₂ t x =
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • (F d t x • G (k-d) t x) := by
  unfold heavyMixedPriceFluxJet
  apply ae_ae_leibniz_flux_value
  intro d hd
  have hdk : d ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  by_cases hs : d < s
  · simp only [ite_eq_left hs]
    filter_upwards [ae_ae_bochnerScalarBand (b d) (u (k-d)),hB d hs,hU (k-d) (Nat.sub_le _ _)] with t ht hb hu
    filter_upwards [ht,hb,hu] with x hx hb' hu'
    exact hx.trans (congrArg₂ (· • ·) hb' hu')
  · have hd_eq : d = s := by omega
    have hk_eq : k = s := by omega
    subst d
    subst k
    simp only [lt_irrefl,ite_false,Nat.sub_self]
    filter_upwards [bochnerBilinearMixed_ae continuousBandVectorMul.flip b₂ u₂,hB₂,hU₂] with t ht hb hu
    rw [ht]
    filter_upwards [continuousBandVectorMul_ae (u₂ t) (b₂ t),hb,hu] with x hx hb' hu'
    exact hx.trans (congrArg₂ (· • ·) hb' hu')

/-- The heavy-weight mixed-norm sum has the same physical representative through
the heavy top order. -/
theorem ae_ae_heavyMixedPriceFluxJet {s k : ℕ} (hk : k ≤ s) (b : ℕ → A) (u : ℕ → U)
    (b₂ : R∞) (u₂ : V₂) (F : ℕ → Time → Band → ℝ) (G : ℕ → Time → Band → H)
    (hB : ∀ d, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b d t x = F d t x)
    (hU : ∀ d, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, u d t x = G d t x)
    (hB₂ : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b₂ t x = F s t x)
    (hU₂ : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, u₂ t x = G 0 t x) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, heavyMixedPriceFluxJet s k b u b₂ u₂ t x =
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • (F d t x • G (k-d) t x) :=
  ae_ae_heavyMixedPriceFluxJet_of_range hk b u b₂ u₂ F G
    (fun d _ => hB d) (fun d _ => hU d) hB₂ hU₂

end DufetelleMath.Analysis
