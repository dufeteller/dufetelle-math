/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Continuity
import LSV.Calibration.V5.Normalization

/-!
# Conditional Lyapunov budgets down to time zero

On a ball of parameters one estimate holds for every positive time and
price. On high sublevels of U the normalized density pays the exponential
cost of R, while on low sublevels one can use its unit mass.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {ι : Type*} [Fintype ι]
namespace Stage
variable (A : Stage P ι)

def u (θ : ι → ℝ) (x y : ℝ) := exp (A.exponent θ x y) / A.partition θ x

theorem u_pos (θ : ι → ℝ) (x y : ℝ) : 0 < A.u θ x y :=
  div_pos (exp_pos _) (A.partition_pos _ _)

theorem mass (θ : ι → ℝ) (x : ℝ) :
    IntegrableOn (A.u θ x) d.I ∧ (∫ y in d.I, A.u θ x y) = 1 := by
  refine ⟨(A.integrable_exp θ x).div_const _,?_⟩
  unfold u
  rw [integral_div]
  exact div_self (A.partition_pos θ x).ne'

theorem u_meas (θ : ι → ℝ) (x : ℝ) : Measurable (A.u θ x) :=
  ((A.measurable_exp θ).comp (measurable_const.prodMk measurable_id)).div_const _

theorem u_continuous (x y : ℝ) : Continuous (fun θ => A.u θ x y) := by
  refine Continuous.div ?_ (A.continuous_partition x) (fun θ => (A.partition_pos θ x).ne')
  unfold exponent
  fun_prop

theorem floor (M : ℝ) :
    ∃ C : ℝ, ∀ t : Ioc (0:ℝ) d.T, ∀ θ, ‖θ‖ ≤ M → ∀ x,
      -(A.atTime t).psi θ x ≤ C := by
  obtain ⟨K,_,hk⟩ := P.segment_bound
  let C := A.L * K + ∑ i, ‖A.test i‖^2 / (2*1)
  refine ⟨C + d.T^2 * |log (d.right-d.left)| + 1/2 * ∑ _ : ι, M^2,?_⟩
  intro t θ hθ x
  let F := A.atTime t
  have ht := Ioc_subset_Icc_self t.property
  have hb (y : ℝ) (hy : y ∈ Ioo d.left d.right) : F.loss 1 0 x y ≤ C := by
    have hu := (P.upper _ ht _ (d.segment (Ioo_subset_Icc_self hy))).trans
      (hk _ ht _ (Ioo_subset_Icc_self hy))
    refine add_le_add (mul_le_mul_of_nonneg_left hu A.positive.le)
      (Finset.sum_le_sum fun i _ => ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Pi.zero_apply,zero_sub,neg_sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((A.test i).norm_coe_le_norm _) _
  have hx := F.trial_interval zero_lt_one 0 θ x d.lt
    (Ioo_subset_Icc_self.trans d.segment) hb
  have hsq : F.t^2 ≤ d.T^2 := pow_le_pow_left₀ F.ht.1.le F.ht.2 2
  have hh : -(F.t^2 * log (d.right-d.left)) ≤ d.T^2 * |log (d.right-d.left)| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
  have hs : ∑ i, (θ i)^2 ≤ ∑ _ : ι, M^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm θ i).trans hθ) _
  simp only [trial,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hx
  change -F.psi θ x ≤ _
  linarith

/-- Uniform in the lower endpoint, with one exponential rate. -/
theorem tail (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L) (M : ℝ) :
    ∃ K : ℝ, ∀ t : Ioc (0:ℝ) d.T, ∀ θ, ‖θ‖ ≤ M → ∀ x y, y ∈ d.I →
      K ≤ P.U (t,y) → (A.atTime t).u θ x y ≤ exp (-(P.rate+P.alpha)*P.U (t,y)) := by
  obtain ⟨C,hC⟩ := A.floor M
  refine ⟨((∑ i, M*‖A.test i‖)+C)/(3*P.alpha*d.T^2),?_⟩
  intro t θ hθ x y hy hu
  have ht := Ioc_subset_Icc_self t.property
  have hp := P.alpha_pos
  have hr := P.rate_pos
  have hT := d.T_pos
  have hs := sq_pos_of_pos t.property.1
  have hn := zero_le_one.trans (P.lower _ ht y hy)
  have he := (div_le_iff₀ (by positivity : 0 < 3*P.alpha*d.T^2)).mp hu
  have hψ : -(t.val^2 * log ((A.atTime t).partition θ x)) ≤ C := hC t θ hθ x
  have hb : ∑ i, θ i * A.test i (x,y) ≤ ∑ i, M*‖A.test i‖ := by
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((norm_le_pi_norm θ i).trans hθ)
      ((A.test i).norm_coe_le_norm _) (abs_nonneg _) ((norm_nonneg _).trans hθ)
  rw [u, ← log_le_log_iff (div_pos (exp_pos _) ((A.atTime t).partition_pos θ x)) (exp_pos _),
    log_div (exp_pos _).ne' ((A.atTime t).partition_pos _ _).ne',log_exp,log_exp,
    sub_le_iff_le_add,exponent]
  apply (div_le_iff₀ hs).mpr
  change (∑ i, θ i * A.test i (x,y)) - A.L * P.U (t,y) ≤ _
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.property.1.le t.property.2 2)
    (show 0 ≤ P.rate+P.alpha by positivity)
  linarith only [mul_le_mul_of_nonneg_right hL hn,mul_le_mul_of_nonneg_right ha hn,hb,hψ,he]

theorem envelope (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L) (M : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ t : Ioc (0:ℝ) d.T, ∀ θ, ‖θ‖ ≤ M → ∀ x y, y ∈ d.I →
        (A.atTime t).u θ x y * P.R (t,y) ≤ B*(A.atTime t).u θ x y + C*P.G y := by
  obtain ⟨K,hK⟩ := A.tail hL M
  obtain ⟨C,hC,h⟩ := P.envelope
  refine ⟨C * exp (P.alpha*K),C,by positivity,hC,?_⟩
  intro t θ hθ x y hy
  have ht := Ioc_subset_Icc_self t.property
  have hu := P.lower _ ht _ hy
  have hr := zero_le_one.trans (hu.trans (P.upper _ ht _ hy))
  have hp := (A.atTime t).u_pos θ x y
  have hg := (exp_pos _).trans_le (P.majorant _ ht _ hy)
  have hb : P.R (t,y) ≤ C*exp (P.alpha*P.U (t,y)) := by
    linarith only [h _ ht _ hy,hu,abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uy (t,y)),
      abs_nonneg (P.Uyy (t,y))]
  rcases le_total (P.U (t,y)) K with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm _ (P.R _)]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he P.alpha_pos.le)) hC.le)) hp.le
  apply le_add_of_nonneg_of_le (by positivity)
  refine (mul_le_mul (hK t θ hθ x y hy he) hb hr (exp_pos _).le).trans ?_
  rw [mul_left_comm _ C,← exp_add,show -(P.rate+P.alpha)*P.U (t,y)+P.alpha*P.U (t,y) =
    -P.rate*P.U (t,y) by ring]
  exact mul_le_mul_of_nonneg_left (P.majorant _ ht _ hy) hC.le

end Stage
end
end LSV.Calibration.V5
