/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ContinuousBandMixedProducts
import Foundations.Analysis.TwoWeightLeibnizBudget

/-! Physical mixed-norm multiplier budgets for the light and heavy price flux jets. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {Time Band H : Type*} [MeasurableSpace Time] {τ : Measure Time}
  [TopologicalSpace Band] [CompactSpace Band] [MeasurableSpace Band] [BorelSpace Band]
  [SecondCountableTopology Band] {μ : Measure Band} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

local notation "U" => (Lp (Lp H 2 μ) 2 τ : Type _)
local notation "A" => (Lp C(Band,ℝ) ⊤ τ : Type _)
local notation "R₂" => (Lp (Lp ℝ 2 μ) 2 τ : Type _)
local notation "R∞" => (Lp (Lp ℝ 2 μ) ⊤ τ : Type _)
local notation "V₂" => (Lp C(Band,H) 2 τ : Type _)
local notation "V∞" => (Lp C(Band,H) ⊤ τ : Type _)

/-- At the light weight the two top scalar price orders use the continuous-band
norm of the undifferentiated or once differentiated state. -/
noncomputable def lightMixedPriceFluxJet (s k : ℕ) (b : ℕ → A) (u : ℕ → U)
    (b₂ : ℕ → R₂) (uTop : ℕ → V∞) : U :=
  ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) •
    if d < s then bochnerBilinearMixed continuousBandScalarMul (b d) (u (k-d))
    else bochnerBilinearMixed continuousBandVectorMul (uTop (k-d)) (b₂ d)

/-- Low scalar derivatives use the uniform scalar norm. At the two highest
orders the scalar uses the square norm and the state uses the two supremum norms. -/
theorem norm_lightMixedPriceFluxJet_le {s k : ℕ} (hk : k ≤ s+1)
    (b : ℕ → A) (u : ℕ → U) (b₂ : ℕ → R₂) (uTop : ℕ → V∞)
    {B U₀ B₂ U₁ : ℝ} (hB : 0 ≤ B) (hU₁ : 0 ≤ U₁)
    (hb : ∀ d ≤ k, d < s → ‖b d‖ ≤ B) (hu : ∀ d ≤ k, ‖u d‖ ≤ U₀)
    (hb₂ : ∀ d ≤ k, s ≤ d → ‖b₂ d‖ ≤ B₂) (huTop : ∀ d ≤ 1, ‖uTop d‖ ≤ U₁) :
    ‖lightMixedPriceFluxJet s k b u b₂ uTop‖ ≤ (2 : ℝ)^k*max (B*U₀) (U₁*B₂) := by
  let term (d e : ℕ) : U := if d < s then bochnerBilinearMixed continuousBandScalarMul (b d) (u e)
    else bochnerBilinearMixed continuousBandVectorMul (uTop e) (b₂ d)
  apply norm_lightLeibnizSum_le term hk
  · intro d hd hs
    simp only [term,ite_eq_left hs]
    exact (norm_mixedContinuousBandScalarMul_le (b d) (u (k-d))).trans
      (mul_le_mul (hb d hd hs) (hu (k-d) (Nat.sub_le _ _)) (norm_nonneg _) hB)
  · intro d hd hs he
    simp only [term,ite_eq_right (not_lt.mpr hs)]
    exact (norm_mixedContinuousBandVectorMul_le (uTop (k-d)) (b₂ d)).trans
      (mul_le_mul (huTop (k-d) he) (hb₂ d hd hs) (norm_nonneg _) hU₁)

/-- At the heavy weight only the highest scalar derivative uses the time
supremum of its square price norm against the state's square-time band norm. -/
noncomputable def heavyMixedPriceFluxJet (s k : ℕ) (b : ℕ → A) (u : ℕ → U)
    (b₂ : R∞) (u₂ : V₂) : U :=
  ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) •
    if d < s then bochnerBilinearMixed continuousBandScalarMul (b d) (u (k-d))
    else bochnerBilinearMixed continuousBandVectorMul.flip b₂ u₂

/-- The heavy jet retains the bound from the two complementary product estimates. -/
theorem norm_heavyMixedPriceFluxJet_le {s k : ℕ} (hk : k ≤ s)
    (b : ℕ → A) (u : ℕ → U) (b₂ : R∞) (u₂ : V₂)
    {B U₀ : ℝ} (hB : 0 ≤ B) (hb : ∀ d ≤ k, d < s → ‖b d‖ ≤ B) (hu : ∀ d ≤ k, ‖u d‖ ≤ U₀) :
    ‖heavyMixedPriceFluxJet s k b u b₂ u₂‖ ≤ (2 : ℝ)^k*max (B*U₀) (‖b₂‖*‖u₂‖) := by
  let term (d e : ℕ) : U := if d < s then bochnerBilinearMixed continuousBandScalarMul (b d) (u e)
    else bochnerBilinearMixed continuousBandVectorMul.flip b₂ u₂
  apply norm_heavyLeibnizSum_le term hk
  · intro d hd hs
    simp only [term,ite_eq_left hs]
    exact (norm_mixedContinuousBandScalarMul_le (b d) (u (k-d))).trans
      (mul_le_mul (hb d hd hs) (hu (k-d) (Nat.sub_le _ _)) (norm_nonneg _) hB)
  · simpa only [term,ite_eq_right (lt_irrefl s)] using norm_mixedContinuousBandVectorMul_flip_le b₂ u₂

end DufetelleMath.Analysis
