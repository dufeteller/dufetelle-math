/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUniformReciprocal
import DufetelleMath.MathematicalFinance.CIRMovingWeakMarketJets

/-! A single bound for the continuous price jets on all time restrictions of a weak market. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : Θ → ℝ → ℝ}
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "dx[" a "]" => fun t => deriv ((a) t)

variable [CompactSpace Θ]

theorem hasCIRUniformPricePath_of_weakMarket (u : C(Θ,weakMarketSpace n)) :
    HasCIRUniformPricePath n (fun t x => weakMarketRepresentative n 0 (u t) x) := by
  refine ⟨?_,(cirBoundedPriceDerivatives_of_weakMarket u).differentiable⟩
  intro k hk
  let i : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact ⟨weakMarketContinuousJets Θ n u i,fun t x =>
    congrFun (iteratedDeriv_weakMarketRepresentative n (u t) k hk).symm x⟩

omit [CompactSpace Θ] in
theorem HasCIRUniformPricePath.continuousJets (hf : HasCIRUniformPricePath (n+1) f) :
    ∃ G : Fin (n+2) → C(Θ,U), (∀ t x, G 0 t x = f t x) ∧
      ∀ t (i : Fin (n+1)) x,
        HasDerivAt (fun y => G i.castSucc t y) (G i.succ t x) x := by
  have H (i : Fin (n+2)) := hf.1 i.val (Nat.le_of_lt_succ i.isLt)
  choose G hG using H
  refine ⟨G,fun t x => (hG 0 t x).trans (congrFun iteratedDeriv_zero x),?_⟩
  intro t i x
  have he : (fun y => G i.castSucc t y) = iteratedDeriv i.val (f t) := funext (hG _ t)
  rw [he,hG,Fin.val_succ,iteratedDeriv_succ]
  exact (hf.2 i.val i.isLt t x).hasDerivAt

theorem HasCIRUniformPricePath.boundedRestrictions (hf : HasCIRUniformPricePath (n+1) f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Θ' : Type} [MetricSpace Θ'] [CompactSpace Θ'] (ι : C(Θ',Θ)),
      ∃ G : Fin (n+2) → C(Θ',U), (∀ i, ‖G i‖ ≤ K) ∧ (∀ t x, G 0 t x = f (ι t) x) ∧
      ∀ t (i : Fin (n+1)) x,
        HasDerivAt (fun y => G i.castSucc t y) (G i.succ t x) x := by
  obtain ⟨G,hG,hD⟩ := hf.continuousJets
  refine ⟨‖G‖,norm_nonneg _,?_⟩
  intro Θ' _ _ ι
  refine ⟨fun i => (G i).comp ι,fun i => ?_,fun t => hG (ι t),fun t => hD (ι t)⟩
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    ((G i).norm_coe_le_norm (ι t)).trans (norm_le_pi_norm G i)

end DufetelleMath.MathematicalFinance
