/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import FixedPointTheorems.brouwer
import Mathlib.Analysis.Real.Sqrt

/-!
# Inverting corrected moments

A bounded continuous moment map becomes onto after adding ε times the
identity. Monotonicity then gives injectivity and the sharp Euclidean
inverse bound, without a lower bound for any covariance matrix.
-/

open Metric Set
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι]

def corrected (F : (ι → ℝ) → ι → ℝ) (ε : ℝ) (θ : ι → ℝ) (i : ι) :=
  F θ i + ε * θ i

/-- Brouwer is applied to an explicit self map of a compact ball.
The radius depends on the prescribed vector and ε. -/
theorem corrected_surjective {F : (ι → ℝ) → ι → ℝ} (hc : Continuous F)
    (B : ι → ℝ) (hb : ∀ θ i, ‖F θ i‖ ≤ ‖B i‖) {ε : ℝ} (hε : 0 < ε) :
    Function.Surjective (corrected F ε) := by
  intro m
  let R := (‖m‖ + ‖B‖) / ε
  have hr : 0 ≤ R := by unfold R; positivity
  let G (θ : ι → ℝ) := ε⁻¹ • (m - F θ)
  have hcG : Continuous G := by unfold G; fun_prop
  have hG (θ : ι → ℝ) : G θ ∈ closedBall (0 : ι → ℝ) R := by
    have hF : ‖F θ‖ ≤ ‖B‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr
      fun i => (hb θ i).trans (norm_le_pi_norm B i)
    unfold G R
    rw [mem_closedBall_zero_iff, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add le_rfl hF)) (inv_pos.mpr hε).le
  let K := closedBall (0 : ι → ℝ) R
  let g : C(K,K) := {
    toFun := fun θ => ⟨G θ, hG θ⟩
    continuous_toFun := (hcG.comp continuous_subtype_val).subtype_mk _
  }
  obtain ⟨θ,hθ⟩ := brouwer_fixed_point K (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0,mem_closedBall_self hr⟩ g
  have he : G θ = θ.val := congrArg Subtype.val hθ
  refine ⟨θ,?_⟩
  funext i
  have hi : ε⁻¹ * (m i - F θ i) = θ.val i := congrFun he i
  rw [corrected, ← hi, mul_inv_cancel_left₀ hε.ne']
  ring

def MomentMonotone (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ θ ψ, 0 ≤ ∑ i, (θ i - ψ i) * (F θ i - F ψ i)

theorem MomentMonotone.inverse_estimate {F : (ι → ℝ) → ι → ℝ}
    (h : MomentMonotone F) {ε : ℝ} (hε : 0 < ε) (θ ψ : ι → ℝ) :
    ε^2 * (∑ i, (θ i - ψ i)^2) ≤ ∑ i, (corrected F ε θ i - corrected F ε ψ i)^2 := by
  have he : (∑ i, (corrected F ε θ i - corrected F ε ψ i)^2) =
      ε^2 * (∑ i, (θ i-ψ i)^2) + 2*ε * (∑ i, (θ i-ψ i) * (F θ i-F ψ i)) +
        ∑ i, (F θ i-F ψ i)^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib,corrected]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (h θ ψ))).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem MomentMonotone.inverse_bound {F : (ι → ℝ) → ι → ℝ}
    (h : MomentMonotone F) {ε : ℝ} (hε : 0 < ε) (θ ψ : ι → ℝ) :
    ‖θ - ψ‖ ≤ Real.sqrt (Fintype.card ι : ℝ) / ε *
      ‖corrected F ε θ - corrected F ε ψ‖ := by
  let w := corrected F ε θ - corrected F ε ψ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h1 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => (θ j - ψ j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg ε)
  have h2 : (∑ j, (w j)^2) ≤ (Fintype.card ι : ℝ) * ‖w‖^2 := by
    calc
      _ ≤ ∑ _j : ι, ‖w‖^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm w j) _
      _ = _ := by simp
  have h3 := (h1.trans (h.inverse_estimate hε θ ψ)).trans h2
  change ‖θ i - ψ i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) / ε * ‖w‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.norm_eq_abs,sq_abs,mul_comm]
  exact h3

theorem MomentMonotone.injective {F : (ι → ℝ) → ι → ℝ} (h : MomentMonotone F)
    {ε : ℝ} (hε : 0 < ε) : Function.Injective (corrected F ε) := by
  intro θ ψ hθ
  have hb := h.inverse_bound hε θ ψ
  rw [hθ, sub_self,norm_zero,mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

end
end LSV.Interval
