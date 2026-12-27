/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An integrated estimate retaining the dissipation

One integrating factor gives the uniform bound on the state and the
integral of the nonnegative loss. Only an a.e. derivative estimate
for an absolutely continuous quantity is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem discounted_bound {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hk : 0 ≤ k)
    {F f g : ℝ → ℝ} (hc : AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt F (f s) s)
    (hp : ∀ s ∈ Icc a b, 0 ≤ F s)
    (hi : IntegrableOn g (Icc a b))
    (hg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), f s + g s ≤ k * F s) :
    ∀ t ∈ Icc a b, F t + (∫ s in Ioc a t, g s) ≤ exp (k*b) * F a := by
  let w := fun s => exp (-k*s)
  let Y := fun s => w s * F s
  have hw (s : ℝ) : HasDerivAt w (w s * -k) s := by
    simpa only [w,mul_one] using ((hasDerivAt_id' s).const_mul (-k)).exp
  have hw' : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_id).exp
  have hy : AbsolutelyContinuousOnInterval Y a b :=
    (hw'.contDiffOn.absolutelyContinuousOnInterval).fun_mul hc
  have hle : ∀ᵐ s ∂volume.restrict (Icc a b), deriv Y s ≤ -w b * g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hd,hg,h] with s hs h₁ h₂ h₃
    have hw₁ : w b ≤ w s :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 (neg_nonpos.mpr hk))
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ w s from (exp_pos _).le)
    have h₅ := mul_le_mul_of_nonneg_right hw₁ h₂
    have he : deriv Y s = w s * -k * F s + w s * f s := ((hw s).mul h₁).deriv
    rw [he]
    linarith
  intro t ht
  have hs : Ioc a t ⊆ Icc a b := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  have hY := hy.mono (show uIcc a t ⊆ uIcc a b by
    rw [uIcc_of_le ht.1,uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hyi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hY.intervalIntegrable_deriv
  have hu := integral_mono_ae hyi (Integrable.const_mul (hi.mono_set hs) (-w b))
    (ae_mono (Measure.restrict_mono hs le_rfl) hle)
  rw [← intervalIntegral.integral_of_le ht.1,hY.integral_deriv_eq_sub,integral_const_mul] at hu
  have hw₁ : w b ≤ w t :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hk))
  have hw₂ : w a ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ha)
  have h₁ := mul_le_mul_of_nonneg_right hw₁ (hp t ht)
  have h₂ := mul_le_mul_of_nonneg_right hw₂ (hp a (left_mem_Icc.mpr hab))
  have he : w b * (F t + ∫ s in Ioc a t, g s) ≤ F a := by
    unfold Y at hu
    linarith
  rw [show w b = (exp (k*b))⁻¹ by rw [← exp_neg,← neg_mul]] at he
  exact (inv_mul_le_iff₀ (exp_pos _)).mp he

end
end LSV.Interval
