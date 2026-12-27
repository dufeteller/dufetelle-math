/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Factor

/-!
# Backward affine tests and identification of the factor transform
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Parameters
variable (P : Parameters) {t freq : ℝ}

def phi (t freq s y : ℝ) := cirPhi P.κ P.σ P.ν freq (t-s) y
def slope (t freq s : ℝ) := cirD P.κ P.σ freq (t-s)

theorem phi_bound (hf : 0 < freq) {s y : ℝ} (hs : s ≤ t) (hy : 0 ≤ y) :
    |P.phi t freq s y| ≤ 1 := by
  have hc := cirC_nonnegative _ P.σ _ P.hk (sub_nonneg.mpr hs)
  have hq : 1 ≤ cirQ P.κ P.σ freq (t-s) := le_add_of_nonneg_right (mul_nonneg hc hf.le)
  have hd : 0 ≤ cirD P.κ P.σ freq (t-s) :=
    div_nonneg (mul_nonneg hf.le (exp_pos _).le) (zero_le_one.trans hq)
  unfold phi cirPhi
  rw [abs_of_pos (exp_pos _),exp_le_one_iff]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr P.positive.le) (log_nonneg hq)).trans (mul_nonneg hd hy))

def backward (t : ℝ) (hf : 0 < freq) : Test P t where
  f := P.phi t freq
  dy s y := -P.slope t freq s * P.phi t freq s y
  dyy s y := (P.slope t freq s)^2 * P.phi t freq s y
  rate s y := -P.generator y (-P.slope t freq s * P.phi t freq s y)
    ((P.slope t freq s)^2 * P.phi t freq s y)
  first := fun _ _ _ _ => cirPhi_derivative_y ..
  second := fun _ _ _ _ => cirPhi_second_y ..
  time := by
    intro s hs y _
    have ht := cirPhi_derivative_time P.κ P.θ P.σ P.ν freq (t-s) y P.hk hf.le
      (sub_nonneg.mpr hs.2) P.index
    have hh := ht.comp s ((hasDerivAt_id' s).const_sub t)
    rw [mul_neg_one] at hh
    exact hh
  bound := by
    refine ⟨1,fun s hs y hy => ?_⟩
    rw [neg_add_cancel,abs_zero,add_zero]
    exact P.phi_bound hf hs.2 hy
  continuous := by
    intro F hF z hz
    have hn : cirQ P.κ P.σ freq (t-z.1) ≠ 0 :=
      (cirQ_positive _ _ _ _ P.hk hf.le (sub_nonneg.mpr hz.1.2)).ne'
    have hq : ContinuousAt (fun w : ℝ × ℝ => cirQ P.κ P.σ freq (t-w.1)) z := by
      unfold cirQ cirC
      fun_prop
    have hd : ContinuousAt (fun w : ℝ × ℝ => P.slope t freq w.1) z := by
      unfold slope cirD cirN
      exact ContinuousAt.div (by fun_prop) hq hn
    have hf : ContinuousAt (fun w : ℝ × ℝ => P.phi t freq w.1 w.2) z :=
      Real.continuous_exp.continuousAt.comp
        (((continuousAt_const (y := -P.ν)).mul (hq.log hn)).sub (hd.mul continuousAt_snd))
    simp only [mem_insert_iff,mem_singleton_iff] at hF
    rcases hF with rfl|rfl|rfl|rfl
    · exact hf.continuousWithinAt
    · apply ContinuousAt.continuousWithinAt
      simp only [generator,drift]
      fun_prop
    · exact (hd.neg.mul hf).continuousWithinAt
    · exact ((hd.pow 2).mul hf).continuousWithinAt

end Parameters

namespace FactorEquation
variable {P : Parameters} {Q : ℝ → ProbabilityMeasure ℝ} {T t : ℝ}
  (H : FactorEquation P T Q)
include H in
theorem transition (ht : t ∈ Ioc 0 T) :
    Transition P.ν (P.c t) (P.d t) (Q 0) (Q t) := by
  refine ⟨P.positive,P.c_pos ht.1,exp_pos _,H.nonnegative 0 ⟨le_rfl,ht.1.le.trans ht.2⟩,
    H.nonnegative _ (Ioc_subset_Icc_self ht),fun s hs => ?_⟩
  have he := H.evolution _ ht (P.backward t hs)
  simp only [Parameters.backward,neg_add_cancel,MeasureTheory.integral_zero,add_zero] at he
  unfold laplace
  rw [← show (∫ y, P.phi t s t y ∂(Q t : Measure ℝ)) = ∫ y, exp (-(y*s)) ∂(Q t : Measure ℝ) by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp [Parameters.phi,cirPhi_initial,mul_comm],
      he]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    unfold Parameters.phi
    rw [sub_zero]
    exact cirPhi_kernel _ _ _ _ _ _ P.hk hs.le ht.1.le

end FactorEquation

end
end LSV.Calibration.CIR
