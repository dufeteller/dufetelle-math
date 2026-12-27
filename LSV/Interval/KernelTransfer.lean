/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Moving the two derivatives off the kernel

The sign from differentiating the reflected kernel cancels the
integration by parts sign. The compact support is uniform in time.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval.FactorKernel
noncomputable section

variable {u v w k : ℝ → ℝ} {K : Set ℝ}

theorem shift (hk : ContDiff ℝ ∞ k) (hu : Continuous u) (hv : Continuous v)
    (hs : HasCompactSupport u) (hs' : HasCompactSupport v)
    (hd : ∀ a, HasDerivAt u (v a) a) (y : ℝ) :
    (∫ a, u a * deriv k (y-a)) = ∫ a, v a * k (y-a) := by
  have hc := (contDiff_infty_iff_deriv.mp hk).2.continuous
  have hh : Continuous (fun a => k (y-a)) := hk.continuous.comp (continuous_const.sub continuous_id)
  have he : Continuous (fun a => -deriv k (y-a)) :=
    (hc.comp (continuous_const.sub continuous_id)).neg
  have hh' (a : ℝ) : HasDerivAt (fun z => k (y-z)) (-deriv k (y-a)) a := by
    simpa only [Function.comp_def,mul_neg,mul_one] using
      ((hk.differentiable (by simp) (y-a)).hasDerivAt.comp a ((hasDerivAt_id' a).const_sub y))
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun a _ => hd a) (fun a _ => hh' a)
    ((hu.mul he).integrable_of_hasCompactSupport hs.mul_right)
    ((hv.mul hh).integrable_of_hasCompactSupport hs'.mul_right)
    ((hu.mul hh).integrable_of_hasCompactSupport hs.mul_right)
  simpa only [mul_neg,integral_neg,neg_inj] using hi

theorem transfer (b : Bump) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hs : HasCompactSupport u) (hs' : HasCompactSupport v) (hs'' : HasCompactSupport w)
    (hd : ∀ a, HasDerivAt u (v a) a) (he : ∀ a, HasDerivAt v (w a) a)
    (hK : ∀ a ∉ K, u a = 0) (y : ℝ) :
    (∫ a in K, u a * deriv (kernel b) (y-a)) = average b v y ∧
    (∫ a in K, u a * deriv (deriv (kernel b)) (y-a)) = average b w y := by
  have heq (k : ℝ → ℝ) :
      (∫ a in K, u a * k (y-a)) = ∫ a, u a * k (y-a) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by rw [hK a ha,zero_mul]
  rw [heq,heq,shift (smooth b) hu hv hs hs' hd,
    shift (contDiff_infty_iff_deriv.mp (smooth b)).2 hu hv hs hs' hd,
    shift (smooth b) hv hw hs' hs'' he]
  exact ⟨rfl,rfl⟩

end
end LSV.Interval.FactorKernel
