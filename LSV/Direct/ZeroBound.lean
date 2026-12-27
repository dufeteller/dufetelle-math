/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FiniteExistence

/-!
# A uniform estimate all the way down to time zero

On a fixed ball of parameters first lower bound the scaled log partition.
Where the potential is large this pays half of the Gibbs exponent.
On the remaining set use the probability mass, even for atomic initial laws.
All constants are independent of the lower endpoint of the time window.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

open scoped BoundedContinuousFunction
variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Direct

structure Basis (P : Potential d) (ι : Type*) where
  test : ι → (ℝ × ℝ →ᵇ ℝ)
  L : ℝ
  hL : 0 < L

namespace Basis
variable (F : Basis P ι)

def win (a : ℝ) (ha : a ∈ Ioc 0 d.T) : Window P ι :=
  ⟨F.test,F.L,F.hL,a,ha⟩

def Fits (W : Window P ι) := W.test = F.test ∧ W.L = F.L

theorem partition_floor (M : ℝ) :
    ∃ C : ℝ, ∀ W : Window P ι, F.Fits W → ∀ t v, ‖v‖ ≤ M → ∀ x,
      -(W.family t).psi v x ≤ C := by
  obtain ⟨l,r,_,hr,hI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (d.isOpen.mem_nhds d.anchor_mem)
  have hin := mem_interior_iff_mem_nhds.mpr hr
  rw [interior_Icc] at hin
  have hk : IsCompact (Icc (0:ℝ) d.T ×ˢ Icc l r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn
    ((P.continuous P.U (by simp)).mono (fun _ hu => ⟨hu.1,hI hu.2⟩))
  let C := F.L * K + ∑ i, ‖F.test i‖^2 / (2*1)
  refine ⟨C + d.T^2 * |log (r-l)| + 1/2 * ∑ _ : ι, M^2,?_⟩
  intro W hW t v hv x
  let A := W.family t
  have hb (y : ℝ) (hy : y ∈ Ioo l r) : A.loss 1 0 x y ≤ C := by
    have hu : P.U (A.t,y) ≤ K := (le_abs_self _).trans (hK _ ⟨A.ht,Ioo_subset_Icc_self hy⟩)
    have hL : A.L = F.L := hW.2
    have htest : A.test = F.test := hW.1
    unfold Family.loss
    rw [hL,htest]
    refine add_le_add (mul_le_mul_of_nonneg_left hu F.hL.le) (Finset.sum_le_sum fun i _ => ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Pi.zero_apply,zero_sub,neg_sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((F.test i).norm_coe_le_norm _) _
  have hx := A.trial_interval zero_lt_one 0 v x (hin.1.trans hin.2)
    (Ioo_subset_Icc_self.trans hI) hb
  have hsq : A.scale ≤ d.T^2 := pow_le_pow_left₀ (W.time_pos _).le (W.time_mem _).2 2
  have hh : -(A.scale * log (r-l)) ≤ d.T^2 * |log (r-l)| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) A.scale_pos.le).trans
      (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
  have hs : ∑ i, (v i)^2 ≤ ∑ _ : ι, M^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm v i).trans hv) _
  simp only [Family.trial,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hx
  change -A.psi v x ≤ _
  linarith

theorem tail (M : ℝ) :
    ∃ K : ℝ, ∀ W : Window P ι, F.Fits W → ∀ t v, ‖v‖ ≤ M → ∀ x y, y ∈ d.I →
      K ≤ P.U (W.time t,y) →
      ((W.family t).fibre v x).u y ≤ exp (-(F.L / d.T^2 / 2) * P.U (W.time t,y)) := by
  obtain ⟨C,hC⟩ := F.partition_floor M
  refine ⟨((∑ i, M * ‖F.test i‖) + C)/(F.L/2),?_⟩
  intro W hW t v hv x y hy hu
  let A := W.family t
  let f := A.fibre v x
  have hl : A.L = F.L := hW.2
  have ht : A.test = F.test := hW.1
  have hz := (le_abs_self _).trans (A.z_bound hv x y)
  rw [Family.bound,ht,le_div_iff₀' A.scale_pos] at hz
  have hψ : -(A.scale * log f.Z) ≤ C := hC W hW t v hv x
  have hU := (div_le_iff₀' (half_pos F.hL)).mp hu
  have he : A.scale * log (f.u y) =
      A.scale * f.z y - F.L * P.U (W.time t,y) - A.scale * log f.Z := by
    rw [f.log_u,mul_sub,mul_sub,← mul_assoc A.scale f.a]
    change _ - A.scale * (A.L / A.scale) * _ - _ = _
    rw [mul_div_cancel₀ _ A.scale_pos.ne',hl]
    rfl
  change f.u y ≤ _
  rw [← log_le_log_iff (f.u_pos y) (exp_pos _),log_exp]
  have hr : F.L / d.T^2 ≤ F.L / A.scale :=
    div_le_div_of_nonneg_left F.hL.le A.scale_pos
      (pow_le_pow_left₀ (W.time_pos t).le (W.time_mem t).2 2)
  apply le_trans (b := -(F.L / A.scale / 2) * P.U (W.time t,y))
  · apply (mul_le_mul_iff_right₀ A.scale_pos).mp
    rw [he,← mul_assoc, mul_neg,← mul_div_assoc,mul_div_cancel₀ _ A.scale_pos.ne']
    change A.scale * A.z v x y - _ - _ ≤ _
    linarith
  exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hr (by norm_num)))
    (P.pos A.ht hy).le

theorem bounded_R (M : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ W : Window P ι, F.Fits W → ∀ t v, ‖v‖ ≤ M → ∀ x,
      (∫ y, P.R (W.time t,y) ∂((W.family t).fibre v x).law) ≤ N := by
  obtain ⟨K,hK⟩ := F.tail M
  let a := F.L / d.T^2 / 2 / 2
  have ha : 0 < a := half_pos (half_pos (div_pos F.hL (pow_pos d.T_pos 2)))
  obtain ⟨C,hC,h⟩ := P.envelope a ha
  let g (y : ℝ) := exp (-(a*P.c)*y^2)
  have hg : Integrable g d.factor := (integrable_exp_neg_mul_sq (mul_pos ha P.c_pos)).integrableOn
  have hpos : 0 ≤ ∫ y, g y ∂d.factor := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨C * exp (a*K) * 1 + C * ∫ y, g y ∂d.factor,by positivity,?_⟩
  intro W hW t v hv x
  let f := (W.family t).fibre v x
  change (∫ y, P.R (f.t,y) ∂f.law) ≤ _
  rw [f.average,← f.mass,← integral_const_mul,← integral_const_mul,
    ← integral_add (f.integrable_u.const_mul _) (hg.const_mul _)]
  refine integral_mono_ae (f.integrable_mul f.integrable_R)
    ((f.integrable_u.const_mul _).add (hg.const_mul _)) ?_
  filter_upwards [d.ae_factor] with y hy
  have hb : P.R (f.t,y) ≤ C * exp (a*P.U (f.t,y)) := by
    linarith only [h _ f.ht _ hy,abs_nonneg (P.Ut (f.t,y)),abs_nonneg (P.Uy (f.t,y)),
      abs_nonneg (P.Uyy (f.t,y))]
  have hp := f.u_pos y
  change f.u y * P.R (f.t,y) ≤ C * exp (a*K) * f.u y + C * g y
  rcases le_total (P.U (f.t,y)) K with hu|hu
  · apply le_add_of_le_of_nonneg _ (mul_pos hC (exp_pos _)).le
    rw [mul_comm (f.u y)]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ha.le)) hC.le)) hp.le
  apply le_add_of_nonneg_of_le (by positivity)
  have ht : f.u y ≤ exp (-(2*a) * P.U (f.t,y)) := by
    rw [show 2*a = F.L / d.T^2 / 2 by unfold a; ring]
    exact hK W hW t v hv x y hy hu
  apply (mul_le_mul ht hb (P.R_pos f.ht hy).le (exp_pos _).le).trans
  rw [mul_left_comm _ C,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hC.le
  linarith only [mul_le_mul_of_nonneg_left (P.lower _ f.ht _ hy) ha.le,ha]

end Basis
end Direct

end
end LSV.Interval
