/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketMultiplier
import DufetelleMath.MathematicalFinance.CIRMovingUniformMarketJets

/-! Uniform bounds and a common additive radius for all shorter market paths. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {s : ℕ} (hs : 2 ≤ s)
  {T₀ T a₀ K : ℝ} {a : Icc (0:ℝ) T₀ → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T₀
local notation "Θ₁" => Icc (0:ℝ) T

noncomputable def cirMovingMarketAlgebraBudget (T : ℝ) (s : ℕ) (K : ℝ) :=
  cirMarketAlgebraBudget T s * K * cirMarketAlgebraBudget T s

theorem cirMovingMarketAlgebraBudget_nonneg (T : ℝ) (s : ℕ) (hK : 0 ≤ K) :
    0 ≤ cirMovingMarketAlgebraBudget T s K := by
  have hc : 0 ≤ cirMarketAlgebraBudget T s :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (cirMarketJetBudget_nonneg T s)
  exact mul_nonneg (mul_nonneg hc hK) hc

theorem cirMovingMarketAlgebraBudget_mono (s : ℕ) (hK : 0 ≤ K) (hT : T ≤ T₀) :
    cirMovingMarketAlgebraBudget T s K ≤ cirMovingMarketAlgebraBudget T₀ s K := by
  have hm : 0 ≤ max 1 (cirUniformScalarPriceProductBudget s) := zero_le_one.trans (le_max_left _ _)
  have hc : 0 ≤ cirMarketAlgebraBudget T s := mul_nonneg hm (cirMarketJetBudget_nonneg T s)
  have he : cirMarketAlgebraBudget T s ≤ cirMarketAlgebraBudget T₀ s :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _)) (by positivity))) hm
  exact mul_le_mul (mul_le_mul_of_nonneg_right he hK) he hc (mul_nonneg (hc.trans he) hK)

theorem exists_cirMovingUniformEmbedding (hf : HasCIRUniformPricePath (s+1) a)
    (hp : 0 < a₀) (he : ∀ t x, a₀ ≤ a t x) :
    ∃ B, 0 ≤ B ∧ ∀ {u : ℝ} (hu : 0 ≤ u) (ι : C(Icc (0:ℝ) u,Θ)),
      HasCIRMovingMarketEmbedding hu hs (a ∘ ι) (cirMovingMarketAlgebraBudget u s B) := by
  obtain ⟨B,hB,hJ⟩ := (hf.inv hp he).boundedRestrictions
  refine ⟨B,hB,?_⟩
  intro u hu ι
  obtain ⟨G,hG,eG,dG⟩ := hJ ι
  exact cirMovingMarketEmbedding_of_jet hu hs (a ∘ ι) G hB hG eG dG

theorem exists_cirMovingAdditiveRadius (s : ℕ) {d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T₀, cirMovingMarketAlgebraBudget t s K*ε < d := by
  let C := cirMovingMarketAlgebraBudget T₀ s K
  have hc : 0 ≤ C := cirMovingMarketAlgebraBudget_nonneg T₀ s hK
  let ε := d/(C+1)
  have hε : 0 < ε := by unfold ε; positivity
  have eq : (C+1)*ε = d := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,hε,fun t ht => ?_⟩
  have h : cirMovingMarketAlgebraBudget t s K < C+1 :=
    (cirMovingMarketAlgebraBudget_mono s hK ht).trans_lt (lt_add_one C)
  exact (mul_lt_mul_of_pos_right h hε).trans_eq eq

end DufetelleMath.MathematicalFinance
