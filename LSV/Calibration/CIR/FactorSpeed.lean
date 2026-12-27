/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Backward
import LSV.Calibration.CIR.FactorColumns

/-!
# Uniform speed of the backward exponential even at the boundary
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Parameters
variable (P : Parameters) {t r s y : ℝ}


def prefactor (t r s : ℝ) := exp (-P.ν*log (cirQ P.κ P.σ r (t-s)))

def speed (t r s y : ℝ) :=
  -P.generator y (-P.slope t r s * P.phi t r s y) ((P.slope t r s)^2 * P.phi t r s y)

def speedBound (r : ℝ) := P.κ*(P.θ*r+1)+P.σ^2/2*r

theorem phi_split (t r s y : ℝ) :
    P.phi t r s y = P.prefactor t r s * FactorProbe.value (P.slope t r s) y := by
  unfold prefactor FactorProbe.value slope phi cirPhi
  rw [← exp_add,sub_eq_add_neg,mul_comm y]

theorem slope_bounds (hr : 0 < r) (hs : s ≤ t) :
    0 < P.slope t r s ∧ P.slope t r s ≤ r ∧ P.prefactor t r s ≤ 1 := by
  have hc := cirC_nonnegative _ P.σ _ P.hk (sub_nonneg.mpr hs)
  have hq : 1 ≤ cirQ P.κ P.σ r (t-s) := le_add_of_nonneg_right (mul_nonneg hc hr.le)
  have hd : exp (-P.κ*(t-s)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.hk.le) (sub_nonneg.mpr hs))
  exact ⟨div_pos (mul_pos hr (exp_pos _)) (zero_lt_one.trans_le hq),
    (div_le_self (mul_nonneg hr.le (exp_pos _).le) hq).trans (mul_le_of_le_one_right hr.le hd),
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.positive.le) (log_nonneg hq))⟩

theorem phi_decay (hr : 0 < r) (hs : s ≤ t) (hy : 0 ≤ y) :
    P.slope t r s * y * P.phi t r s y ≤ 1 := by
  let d := P.slope t r s
  obtain ⟨hd,_,hp⟩ := P.slope_bounds hr hs
  rw [P.phi_split,FactorProbe.value,mul_comm y,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),one_mul]
  have h := mul_le_of_le_one_right (mul_nonneg hd.le hy) hp
  exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (d*y)))

theorem speed_bound (hr : 0 < r) (hs : s ≤ t) (hy : 0 ≤ y) :
    ‖P.speed t r s y‖ ≤ P.speedBound r := by
  obtain ⟨hd,hd',_⟩ := P.slope_bounds hr hs
  have hp : 0 ≤ P.phi t r s y := (exp_pos _).le
  have ha := P.phi_decay hr hs hy
  have h₁ := mul_le_mul hd' ((le_abs_self _).trans (P.phi_bound hr hs hy)) hp hr.le
  have h₂ := mul_le_mul hd' ha (mul_nonneg (mul_nonneg hd.le hy) hp) hr.le
  have hk := P.hk
  have ht := P.ht
  rw [Real.norm_eq_abs,speed,abs_neg,generator,drift]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hd,abs_of_nonneg hp,abs_of_pos hk,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have hu := abs_sub P.θ y
    rw [abs_of_pos ht,abs_of_nonneg hy] at hu
    exact (mul_le_mul_of_nonneg_right hu (mul_nonneg hd.le hp)).trans
      (by linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,ha])
  · rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg P.σ)]

theorem speed_eq (t r s : ℝ) (hy : 0 ≤ y) :
    P.speed t r s y = -(P.prefactor t r s * Sequence.Limit.reaction P (P.slope t r s) y) := by
  rw [speed,generator,P.phi_split,Sequence.Limit.reaction,mul_pow,sq_sqrt hy]
  ring

theorem reaction_bound (hr : 0 < r) (hy : 0 ≤ y) :
    ‖Sequence.Limit.reaction P r y‖ ≤ P.speedBound r := by
  have hh := P.speed_bound hr (le_refl (0:ℝ)) hy
  rw [P.speed_eq _ _ _ hy,norm_neg] at hh
  simpa [prefactor,slope,cirD,cirN,cirQ,cirC] using hh

theorem speed_continuous (hr : 0 < r) {z : ℝ × ℝ} (hz : z.1 ≤ t) :
    ContinuousAt (Function.uncurry (P.speed t r)) z := by
  have hn : cirQ P.κ P.σ r (t-z.1) ≠ 0 :=
    (cirQ_positive _ _ _ _ P.hk hr.le (sub_nonneg.mpr hz)).ne'
  have hq : ContinuousAt (fun w : ℝ × ℝ => cirQ P.κ P.σ r (t-w.1)) z := by
    unfold cirQ cirC
    fun_prop
  have hd : ContinuousAt (fun w : ℝ × ℝ => P.slope t r w.1) z := by
    unfold slope cirD cirN
    exact ContinuousAt.div (by fun_prop) hq hn
  have hf : ContinuousAt (fun w : ℝ × ℝ => P.phi t r w.1 w.2) z :=
    Real.continuous_exp.continuousAt.comp
      (((continuousAt_const (y := -P.ν)).mul (hq.log hn)).sub (hd.mul continuousAt_snd))
  change ContinuousAt (fun w : ℝ × ℝ => P.speed t r w.1 w.2) z
  simp only [speed,generator,drift]
  fun_prop

end Parameters
end
end LSV.Calibration.CIR
