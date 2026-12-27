/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorPrice

/-!
# A tangent inequality for the homogeneous cost under planar convolution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Chain (area spanTime)
namespace InteriorFlow
variable {F G : Field} {T c d K x t r : ℝ} {m n : ℕ}

open scoped Convolution
open ContinuousLinearMap (lsmul)
variable {z : ℝ × ℝ} {N : ℕ} {f g : Field}


theorem convolution (n : ℕ) (f : Field) (z : ℝ × ℝ) :
    lsvMollify n f z = ∫ w, lsvKernel n (z-w)*f w := by
  rw [lsvMollify,convolution_lsmul_swap]
  rfl

theorem conv_int (n : ℕ) (hf : Integrable f) (z : ℝ × ℝ) :
    Integrable (fun w => lsvKernel n (z-w)*f w) :=
  ((lsvKernel_compact n).convolutionExists_left (lsmul ℝ ℝ)
    (lsvKernel_smooth n).continuous hf.locallyIntegrable z).integrable_swap

theorem tangent {s : ℝ} (hs : 0 < s) (x : ℝ) (N : ℕ) :
    s^N*((1-(N:ℝ))+(N:ℝ)/s*|x|) ≤ |x|^N := by
  have hh := one_add_mul_le_pow (show -2 ≤ |x|/s-1 by linarith [div_nonneg (abs_nonneg x) hs.le]) N
  rw [add_sub_cancel,div_pow] at hh
  rw [mul_comm,← le_div_iff₀ (pow_pos hs N)]
  exact le_trans (le_of_eq (by ring)) hh

theorem jensen (hq : Integrable F) (hg : Integrable G) (he : Integrable f)
    (hp : 0 < lsvMollify n F z) (hn : N ≠ 0)
    (hw : ∀ w, 0 ≤ F w ∧ ∃ x, G w = F w*x ∧ F w*|x|^N ≤ f w) :
    lsvMollify n F z * (|lsvMollify n G z|/lsvMollify n F z)^N ≤ lsvMollify n f z := by
  let s := |lsvMollify n G z|/lsvMollify n F z
  change lsvMollify n F z * s^N ≤ _
  rcases (div_nonneg (abs_nonneg (lsvMollify n G z)) hp.le).eq_or_lt with h|hs
  · rw [show s = 0 from h.symm,zero_pow hn,mul_zero]
    apply lsvMollify_nonneg
    exact ae_of_all _ fun w => by
      obtain ⟨hb,x,_,hh⟩ := hw w
      exact (by positivity : 0 ≤ F w*|x|^N).trans hh
  change 0 < s at hs
  have hi := (conv_int n hq z).const_mul (1-(N:ℝ))
  have hj := (conv_int n hg z).abs.const_mul ((N:ℝ)/s)
  have hh : (∫ w, s^N*((1-(N:ℝ))*(lsvKernel n (z-w)*F w)+
      (N:ℝ)/s*|lsvKernel n (z-w)*G w|)) ≤ lsvMollify n f z := by
    rw [convolution]
    apply integral_mono ((hi.add hj).const_mul _) (conv_int n he z)
    intro w
    obtain ⟨hb,x,hx,he'⟩ := hw w
    have hk := lsvKernel_nonneg n (z-w)
    dsimp only [Pi.add_apply]
    rw [hx,abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hb]
    apply le_trans _ (mul_le_mul_of_nonneg_left he' hk)
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tangent hs x N) hb) hk)
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul,
    ← convolution] at hh
  have h₀ : |lsvMollify n G z| ≤ ∫ w, |lsvKernel n (z-w)*G w| := by
    rw [convolution]
    exact abs_integral_le_integral_abs
  refine le_trans ?_ hh
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (le_refl ((1-(N:ℝ))*lsvMollify n F z))
    (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (N:ℝ)/s))) (pow_nonneg hs.le N))
  rw [show |lsvMollify n G z| = s*lsvMollify n F z from (div_mul_cancel₀ _ hp.ne').symm]
  exact le_of_eq (by field_simp;ring)

end InteriorFlow

end
end LSV.Calibration.CIR
