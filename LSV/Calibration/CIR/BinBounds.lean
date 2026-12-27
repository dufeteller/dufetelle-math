/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BinControl
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Uniform size and Lipschitz bounds for the logarithmic partition
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open Flux (radius radius_pos radius_le)
namespace Bin
variable {x y a b r ν : ℝ} (i : ℕ)


variable {R : ℝ}

theorem mask_uniform (x : ℝ) :
    |mask i x| ≤ K ∧ |deriv (mask i) x| ≤ K ∧ |deriv (deriv (mask i)) x| ≤ K := by
  have he : deriv (mask i) = fun v => deriv (shape (decide (i = 0))) (v-shift i) :=
    funext fun _ => deriv_comp_sub_const _ _ _
  rw [he,deriv_comp_sub_const]
  exact shape_uniform _ _

theorem derivative : deriv (f i) = fun x => mask i x + x*deriv (mask i) x := by
  funext x
  simpa only [one_mul] using! ((hasDerivAt_id' x).mul
    (((mask_smooth i).differentiable (by simp) x).hasDerivAt)).deriv

theorem second (x : ℝ) :
    deriv (deriv (f i)) x = deriv (mask i) x + (deriv (mask i) x + x*deriv (deriv (mask i)) x) := by
  rw [derivative]
  have hh := (contDiff_infty_iff_deriv.mp (mask_smooth i)).2
  simpa only [one_mul] using! (((mask_smooth i).differentiable (by simp) x).hasDerivAt.fun_add
    ((hasDerivAt_id' x).mul (hh.differentiable (by simp) x).hasDerivAt)).deriv

theorem bounds (hR : 1 ≤ R) (hx : |x| ≤ R) :
    |f i x| ≤ 3*K*R ∧ |deriv (f i) x| ≤ 3*K*R ∧ |deriv (deriv (f i)) x| ≤ 3*K*R := by
  obtain ⟨hl,hm,hu⟩ := mask_uniform i x
  have hk := K_one
  have hj : 0 ≤ K := zero_le_one.trans hk
  have hh : K ≤ K*R := le_mul_of_one_le_right hj hR
  have hs (b : ℝ) (hb : |b| ≤ K) : |x*b| ≤ K*R := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul hb hx (abs_nonneg _) hj
  rw [second,derivative]
  refine ⟨(hs _ hl).trans (by linarith), (abs_add_le ..).trans ?_,(abs_add_le ..).trans ?_⟩
  · linarith [hs _ hm]
  exact (add_le_add hm ((abs_add_le ..).trans (add_le_add hm (hs _ hu)))).trans (by linarith)

theorem lip (hR : 1 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |f i y - f i x| ≤ 3*K*R*|y-x| ∧ |deriv (f i) y - deriv (f i) x| ≤ 3*K*R*|y-x| := by
  have hh {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hb : ∀ t, |t| ≤ R → |deriv g t| ≤ 3*K*R) :
      |g y-g x| ≤ 3*K*R*|y-x| :=
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hg.differentiable (by simp) z)
      (fun z hz => hb z (abs_le.mpr hz)) (abs_le.mp hx) (abs_le.mp hy)
  exact ⟨hh (smooth i) (fun _ hz => (bounds i hR hz).2.1),
    hh (contDiff_infty_iff_deriv.mp (smooth i)).2 (fun _ hz => (bounds i hR hz).2.2)⟩

end Bin
end
end LSV.Calibration.CIR
