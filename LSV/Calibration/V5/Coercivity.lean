/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Gibbs

/-!
# Uniform lower bound (B) for the penalized reconstruction

Only the common integrable envelope is used. The marginal can be singular
and the competing density can vanish. This statement concerns finite energy.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {ι : Type*} [Fintype ι]

theorem Stage.coercivity (A : Stage P ι) (Q : ProbabilityMeasure ℝ)
    (hL : 2*P.rate*d.T^2 ≤ A.L) {p : ℝ × ℝ → ℝ} (hp : (A.problem Q).Admissible p) :
    (1/2:ℝ) * (∫ w, p w * (A.problem Q).V w ∂(A.problem Q).ν) -
      d.T^2 * exp (-1) * (∫ y in d.I, P.G y) ≤ (A.problem Q).free p := by
  let c := d.T^2 * exp (-1)
  have ht := Ioc_subset_Icc_self A.ht
  have ht2 := pow_le_pow_left₀ A.ht.1.le A.ht.2 2
  have ht0 := sq_pos_of_pos A.ht.1
  have hr := P.rate_pos
  have hi : Integrable (fun w => c * P.G w.2) (A.problem Q).ν :=
    (integrable_const (μ := (Q : Measure ℝ)) c).mul_prod P.integrable
  have he : (∫ w, c * P.G w.2 ∂(A.problem Q).ν) = c * ∫ y in d.I, P.G y := by
    refine (integral_prod _ hi).trans ?_
    simp [integral_const_mul]
  have h : ∀ᵐ w ∂(A.problem Q).ν, (1/2:ℝ) * (p w * (A.problem Q).V w) -
      c * P.G w.2 ≤ A.t^2 * (p w * log (p w)) + p w * (A.problem Q).V w := by
    have hs : ∀ᵐ w ∂(A.problem Q).ν, w.2 ∈ d.I :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem d.isOpen.measurableSet)
    filter_upwards [hp.nonnegative,hs] with w hw hy
    let V := A.L * P.U (A.t,w.2)
    have h₁ : P.rate * P.U (A.t,w.2) ≤ V / (2*A.t^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold V
      have hh := (mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 2*P.rate)).trans hL
      linarith only [mul_le_mul_of_nonneg_right hh (zero_le_one.trans (P.lower _ ht _ hy))]
    have h₂ : A.t^2 * exp (-1-V/(2*A.t^2)) ≤ c * P.G w.2 := by
      rw [sub_eq_add_neg, exp_add,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right ht2 (exp_pos _).le)
        ((exp_le_exp.mpr (by linarith only [h₁])).trans (P.majorant _ ht _ hy))
        (exp_pos _).le (by unfold c; positivity)
    have h₃ := mul_le_mul_of_nonneg_left (Interval.entropy_tangent hw
      (-1-V/(2*A.t^2))) ht0.le
    have h₄ : A.t^2 * (p w * (V/(2*A.t^2))) = p w * V / 2 := by field_simp [A.ht.1.ne']
    change 1/2 * (p w * V) - c * P.G w.2 ≤ A.t^2 * (p w * log (p w)) + p w * V
    linarith only [h₂,h₃,h₄]
  have hb := integral_mono_ae ((hp.potential.const_mul (1/2:ℝ)).sub hi)
    ((hp.entropy.const_mul (A.t^2)).add hp.potential) h
  simp only [Pi.sub_apply,Pi.add_apply] at hb
  rw [integral_sub (hp.potential.const_mul _) hi,integral_add (hp.entropy.const_mul _)
    hp.potential,he,integral_const_mul,integral_const_mul] at hb
  exact hb

end
end LSV.Calibration.V5
