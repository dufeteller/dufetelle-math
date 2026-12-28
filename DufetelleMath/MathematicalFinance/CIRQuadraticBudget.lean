/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRQuadraticSystem
import Mathlib.Tactic.Ring

/-! Explicit bounds for the augmented quadratic system. -/

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open ContinuousLinearMap

variable {A X : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p k : X →L[ℝ] A) (L : (A × A) →L[ℝ] X) (B : (A × A) →L[ℝ] X →L[ℝ] X)

local notation "U" => (X × A × A)
local notation "E" => (A × U)

noncomputable section

def cirStateVariationBudget (M : ℝ) := 1 + 2*M

def cirPairVariationBudget (M K : ℝ) := cirStateVariationBudget M * K + 1

def cirQuadraticInteractionBudget (M K N : ℝ) :=
  cirPairVariationBudget M K * (2*M + 1) + cirStateVariationBudget M * N

theorem norm_cirPriceVariation_le (a : A) : ‖cirPriceVariation a‖ ≤ ‖a‖ := by
  change max ‖a‖ ‖(1/2 : ℝ) • a‖ ≤ ‖a‖
  refine max_le le_rfl ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith [norm_nonneg a]

variable {M K N : ℝ}

private theorem budgetApply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : F →L[ℝ] G} (hT : ‖T‖ ≤ M) (x : F) :
    ‖T x‖ ≤ M * ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

theorem norm_cirStateVariation_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (x : X) :
    ‖cirStateVariation p k x‖ ≤ cirStateVariationBudget M * ‖x‖ := by
  have hm := (norm_nonneg p).trans hp
  change max ‖x‖ ‖cirPriceVariation (p x - k x)‖ ≤ (1+2*M)*‖x‖
  refine max_le ?_ ((norm_cirPriceVariation_le _).trans ((norm_sub_le _ _).trans ?_))
  · linarith [mul_nonneg hm (norm_nonneg x)]
  · linarith [budgetApply hp x,budgetApply hk x,norm_nonneg x]

theorem norm_cirPairVariation_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hL : ‖L‖ ≤ K) (z : A × A) :
    ‖cirPairVariation p k L z‖ ≤ cirPairVariationBudget M K * ‖z‖ := by
  have hm := (norm_nonneg p).trans hp
  have hs : 0 ≤ cirStateVariationBudget M := by unfold cirStateVariationBudget; positivity
  change ‖cirStateVariation p k (L z) + ((0 : X),z)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [Prod.norm_def ((0 : X),z),norm_zero,max_eq_right (norm_nonneg z),cirPairVariationBudget,
    add_mul,one_mul,mul_assoc]
  exact add_le_add ((norm_cirStateVariation_le p k hp hk _).trans
    (mul_le_mul_of_nonneg_left (budgetApply hL z) hs)) le_rfl

theorem norm_cirMarketVariation_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hL : ‖L‖ ≤ K) :
    ‖cirMarketVariation p k L‖ ≤ cirPairVariationBudget M K := by
  have hm := (norm_nonneg p).trans hp
  have hK := (norm_nonneg L).trans hL
  have hq : 0 ≤ cirPairVariationBudget M K := by
    unfold cirPairVariationBudget cirStateVariationBudget
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hq fun a => ?_
  exact (norm_cirPairVariation_le p k L hp hk hL _).trans
    (mul_le_mul_of_nonneg_left (norm_cirPriceVariation_le a) hq)

private theorem norm_ratio_term (hp : ‖p‖ ≤ M) {a : A} {x : X} {r s : ℝ}
    (ha : ‖a‖ ≤ r) (hx : ‖x‖ ≤ s) : ‖a*p x‖ ≤ M*r*s := by
  have hm := (norm_nonneg p).trans hp
  have hr := (norm_nonneg a).trans ha
  exact (norm_mul_le _ _).trans ((mul_le_mul ha ((budgetApply hp x).trans
    (mul_le_mul_of_nonneg_left hx hm)) (norm_nonneg _) hr).trans_eq (by ring))

theorem norm_cirRatioInteraction_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (v w : E) :
    ‖cirRatioInteraction p k v w‖ ≤ 2*M*‖v‖*‖w‖ := by
  have hx := (norm_fst_le w.2).trans (norm_snd_le w)
  have hz := ((norm_fst_le v.2.2).trans (norm_snd_le v.2)).trans (norm_snd_le v)
  rw [cirRatioInteraction_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_ratio_term p hp (norm_fst_le v) hx,norm_ratio_term k hk hz hx]

theorem norm_cirPairInteraction_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (v w : E) :
    ‖cirPairInteraction p k v w‖ ≤ (2*M + 1)*‖v‖*‖w‖ := by
  have hh := norm_cirRatioInteraction_le p k hp hk v w
  have hi (u : E) : ‖u.2.2.2‖ ≤ ‖u‖ :=
    ((norm_snd_le u.2.2).trans (norm_snd_le u.2)).trans (norm_snd_le u)
  have hq := (norm_mul_le v.2.2.2 w.2.2.2).trans
    (mul_le_mul (hi v) (hi w) (norm_nonneg _) (norm_nonneg _))
  rw [cirPairInteraction_apply,Prod.norm_def]
  refine max_le ?_ ?_
  · linarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [norm_sub_le (cirRatioInteraction p k v w) (v.2.2.2*w.2.2.2),
      norm_nonneg (cirRatioInteraction p k v w),norm_nonneg (v.2.2.2*w.2.2.2)]

/-- All operator estimates depend only on the common coefficient and moment bounds. -/
theorem norm_cirQuadraticInteraction_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (hL : ‖L‖ ≤ K) (hB : ‖B‖ ≤ N) :
    ‖cirQuadraticInteraction p k L B‖ ≤ cirQuadraticInteractionBudget M K N := by
  have hm := (norm_nonneg p).trans hp
  have hK := (norm_nonneg L).trans hL
  have hN := (norm_nonneg B).trans hB
  have hs : 0 ≤ cirStateVariationBudget M := by unfold cirStateVariationBudget; positivity
  have hq : 0 ≤ cirPairVariationBudget M K := by unfold cirPairVariationBudget; positivity
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by unfold cirQuadraticInteractionBudget; positivity)
    (fun v w => ?_)
  rw [cirQuadraticInteraction_apply]
  have h₁ := (norm_cirPairVariation_le p k L hp hk hL _).trans
    (mul_le_mul_of_nonneg_left (norm_cirPairInteraction_le p k hp hk v w) hq)
  have hz := (norm_snd_le v.2).trans (norm_snd_le v)
  have hx := (norm_fst_le w.2).trans (norm_snd_le w)
  have hb : ‖B v.2.2 w.2.1‖ ≤ N * ‖v‖ * ‖w‖ :=
    (B.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul hB hz (norm_nonneg _) hN)
      hx (norm_nonneg _) (by positivity))
  have h₂ := (norm_cirStateVariation_le p k hp hk _).trans (mul_le_mul_of_nonneg_left hb hs)
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold cirQuadraticInteractionBudget; ring))

end

end DufetelleMath.MathematicalFinance.BanachLSV
