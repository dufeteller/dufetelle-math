/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakMarketRepresentative
import Foundations.Analysis.WeakMarketSpace
import Foundations.Analysis.LinearRelations
import Mathlib.Topology.ContinuousMap.Algebra

/-! Classical lower jets of the path space of bounded weak derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

local notation "B" => BoundedContinuousFunction ℝ ℝ
local notation "Z" => Lp ℝ ∞ (volume : Measure ℝ)
local notation "W[" n "]" => (weakMarketSpace n : Type)

private theorem representative_linear {f g : Z} {F G H : B} (a b : ℝ)
    (hf : f =ᵐ[volume] ⇑F) (hg : g =ᵐ[volume] ⇑G)
    (hh : (a • f + b • g : Z) =ᵐ[volume] ⇑H) : H = a • F + b • G := by
  apply DFunLike.coe_injective
  apply (H.continuous.ae_eq_iff_eq volume (a • F + b • G).continuous).mp
  filter_upwards [hf,hg,hh,Lp.coeFn_add (a • f) (b • g),Lp.coeFn_smul a f,Lp.coeFn_smul b g]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [← h₃,h₄,Pi.add_apply,h₅,h₆,Pi.smul_apply,Pi.smul_apply,h₁,h₂]
  rfl

theorem exists_weakMarketRepresentative (n : ℕ) (k : Fin (n+1)) :
    ∃ L : W[n] →L[ℝ] B, ‖L‖ ≤ 1 ∧ ∀ u, u.val k.castSucc =ᵐ[volume] ⇑(L u) := by
  let R (u : W[n]) (F : B) := u.val k.castSucc =ᵐ[volume] ⇑F
  have hc : RespectsLinearCombinations R := by
    intro u v F G H hu hv a b hh
    exact representative_linear a b hu hv hh
  refine exists_continuousLinearMap_of_relation hc zero_le_one fun u => ?_
  obtain ⟨F,hF,h⟩ := exists_boundedContinuous_of_weakMarketDerivative _ _ (weakMarketSpace_test n u k)
  exact ⟨F,(h.trans (weakMarketSpace_coord_le n u _)).trans_eq (one_mul _).symm,hF⟩

noncomputable def weakMarketRepresentative (n : ℕ) (k : Fin (n+1)) : W[n] →L[ℝ] B :=
  (exists_weakMarketRepresentative n k).choose

theorem weakMarketRepresentative_ae (n : ℕ) (k : Fin (n+1)) (u : W[n]) :
    u.val k.castSucc =ᵐ[volume] ⇑(weakMarketRepresentative n k u) :=
  (exists_weakMarketRepresentative n k).choose_spec.2 u

theorem norm_weakMarketRepresentative_le (n : ℕ) (k : Fin (n+1)) (u : W[n]) :
    ‖weakMarketRepresentative n k u‖ ≤ ‖u‖ :=
  ((weakMarketRepresentative n k).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (exists_weakMarketRepresentative n k).choose_spec.1
      (norm_nonneg u)).trans_eq (one_mul _))

theorem hasDerivAt_weakMarketRepresentative (n : ℕ) (k : Fin n) (u : W[n]) (x : ℝ) :
    HasDerivAt (fun y => weakMarketRepresentative n k.castSucc u y)
      (weakMarketRepresentative n k.succ u x) x :=
  hasDerivAt_of_weakMarketDerivative _ _ (weakMarketSpace_test n u k.castSucc) _ _
    (weakMarketRepresentative_ae n k.castSucc u) (weakMarketRepresentative_ae n k.succ u) x

variable (Θ : Type*) [TopologicalSpace Θ] [CompactSpace Θ]

/-- Every weak derivative below the last has a bounded representative continuous in
time for the uniform spatial norm. The last derivative itself remains in L∞. -/
noncomputable def weakMarketContinuousJets (n : ℕ) :
    C(Θ,W[n]) →L[ℝ] (Fin (n+1) → C(Θ,B)) :=
  ContinuousLinearMap.pi fun k => (weakMarketRepresentative n k).compLeftContinuous ℝ Θ

theorem norm_weakMarketContinuousJets_le (n : ℕ) (u : C(Θ,W[n])) (k : Fin (n+1)) :
    ‖weakMarketContinuousJets Θ n u k‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  exact fun t => (norm_weakMarketRepresentative_le n k (u t)).trans (u.norm_coe_le_norm t)

omit [CompactSpace Θ] in
theorem hasDerivAt_weakMarketContinuousJets (n : ℕ) (u : C(Θ,W[n])) (t : Θ) (k : Fin n) (x : ℝ) :
    HasDerivAt (fun y => weakMarketContinuousJets Θ n u k.castSucc t y)
      (weakMarketContinuousJets Θ n u k.succ t x) x :=
  hasDerivAt_weakMarketRepresentative n k (u t) x

end DufetelleMath.Analysis
