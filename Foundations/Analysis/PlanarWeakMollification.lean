/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PlanarMollifier
import Foundations.Analysis.PlanarWeakTests

/-! # Planar Weak Mollification -/

open MeasureTheory Set ContinuousLinearMap
open scoped Topology Convolution ContDiff
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- Reflection/translation of the kernel is an actual smooth compact test. -/
def reflectedKernelTest (n : ℕ) (z : ℝ × ℝ) : smoothCompactTests :=
  ⟨fun t => lsvKernel n (z-t),
    (lsvKernel_smooth n).comp (contDiff_const.sub contDiff_id), by
      let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
        { toFun := fun t => z-t
          invFun := fun t => z-t
          left_inv := fun t => sub_sub_cancel z t
          right_inv := fun t => sub_sub_cancel z t
          continuous_toFun := continuous_const.sub continuous_id
          continuous_invFun := continuous_const.sub continuous_id }
      exact (lsvKernel_compact n).comp_homeomorph e⟩

theorem reflectedKernelTest_derivative (n : ℕ) (z t v : ℝ × ℝ) :
    smoothTestDerivative v (reflectedKernelTest n z) t = -fderiv ℝ (lsvKernel n) (z-t) v := by
  have hd := ((lsvKernel_smooth n).differentiable (by simp) (z-t)).hasFDerivAt.comp t
    ((hasFDerivAt_const z t).sub (hasFDerivAt_id t))
  have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) hd.fderiv
  change fderiv ℝ (fun t => lsvKernel n (z-t)) t v = -fderiv ℝ (lsvKernel n) (z-t) v
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, sub_apply, zero_apply, neg_apply,
    ContinuousLinearMap.id_apply, zero_sub, map_neg] using he


theorem lsvMollify_eq_right (n : ℕ) (f : (ℝ × ℝ) → ℝ) :
    lsvMollify n f = f ⋆[lsmul ℝ ℝ, volume] lsvKernel n := by
  funext z
  rw [lsvMollify, convolution_lsmul_swap, convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => mul_comm _ _)

/-- Directional derivative of convolution, with the scalar integral exposed. -/
theorem lsvMollify_derivative_kernel (n : ℕ) (p : (ℝ × ℝ) → ℝ)
    (hp : Integrable p volume) (z v : ℝ × ℝ) :
    fderiv ℝ (lsvMollify n p) z v = ∫ t, p t*fderiv ℝ (lsvKernel n) (z-t) v := by
  have hd := (lsvKernel_compact n).hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hp.locallyIntegrable ((lsvKernel_smooth n).of_le (by simp : (1 : ℕ∞) ≤ ∞)) z
  have hks : ContDiff ℝ ∞ (fderiv ℝ (lsvKernel n)) := (lsvKernel_smooth n).fderiv_right (by simp)
  have hi := ((lsvKernel_compact n).fderiv ℝ).convolutionExists_right
    ((lsmul ℝ ℝ).precompR (ℝ × ℝ)) hp.locallyIntegrable hks.continuous z
  rw [lsvMollify_eq_right, hd.fderiv, convolution_def, integral_apply hi]
  rfl

/-- A weak directional derivative commutes with convolution against any
smooth compactly supported real kernel. -/
theorem weak_derivative_convolution_of_smooth_compact
    (p D kernel : ℝ × ℝ → ℝ) (hp : Integrable p volume)
    (hk : ContDiff ℝ ∞ kernel) (hK : HasCompactSupport kernel)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ t, D t * φ t) =
      -(∫ t, p t * smoothTestDerivative v φ t)) (z : ℝ × ℝ) :
    fderiv ℝ (p ⋆[lsmul ℝ ℝ, volume] kernel) z v =
      (D ⋆[lsmul ℝ ℝ, volume] kernel) z := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun t => z - t
      invFun := fun t => z - t
      left_inv := fun t => sub_sub_cancel z t
      right_inv := fun t => sub_sub_cancel z t
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  let φ : smoothCompactTests :=
    ⟨fun t => kernel (z - t), hk.comp (contDiff_const.sub contDiff_id),
      hK.comp_homeomorph e⟩
  have hdφ (t : ℝ × ℝ) :
      smoothTestDerivative v φ t = -fderiv ℝ kernel (z - t) v := by
    have hd := ((hk.differentiable (by simp) (z - t)).hasFDerivAt.comp t)
      ((hasFDerivAt_const z t).sub (hasFDerivAt_id t))
    have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) hd.fderiv
    change fderiv ℝ (fun t => kernel (z - t)) t v = -fderiv ℝ kernel (z - t) v
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, sub_apply, zero_apply, neg_apply,
      ContinuousLinearMap.id_apply, zero_sub, map_neg] using he
  have hd := hK.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hp.locallyIntegrable (hk.of_le (by simp : (1 : ℕ∞) ≤ ∞)) z
  have hks : ContDiff ℝ ∞ (fderiv ℝ kernel) := hk.fderiv_right (by simp)
  have hi := (hK.fderiv ℝ).convolutionExists_right
    ((lsmul ℝ ℝ).precompR (ℝ × ℝ)) hp.locallyIntegrable hks.continuous z
  have hw := hweak φ
  simp only [hdφ, mul_neg, integral_neg, neg_neg] at hw
  rw [hd.fderiv, convolution_def, integral_apply hi, convolution_def]
  exact hw.symm

/-- A weak derivative commutes with the constructed mollification. The
only derivative premise is integration by parts against all smooth compact
tests; smoothness or a regularized chain rule for p is not assumed. -/
theorem weak_derivative_mollify (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ t, D t*φ t) =
      -(∫ t, p t*smoothTestDerivative v φ t)) (n : ℕ) (z : ℝ × ℝ) :
    fderiv ℝ (lsvMollify n p) z v = lsvMollify n D z := by
  rw [lsvMollify_eq_right n p, lsvMollify_eq_right n D]
  exact weak_derivative_convolution_of_smooth_compact p D (lsvKernel n) hp
    (lsvKernel_smooth n) (lsvKernel_compact n) v hweak z
end
end LSV
