/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDirections

/-!
# Commutation in time away from the endpoints of the truncated equation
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

theorem near {z w : ℝ × ℝ} (h : lsvKernel n (z-w) ≠ 0) :
    ‖z-w‖ < 1 / ((n:ℝ)+1) := by
  change z-w ∈ Function.support (lsvKernel n) at h
  rw [lsvKernel,(lsvMollifierBump n).support_normed_eq] at h
  simpa [lsvMollifierBump] using h

theorem inside {z w : ℝ × ℝ} (h : lsvKernel n (z-w) ≠ 0)
    (hn : 1 / ((n:ℝ)+1) ≤ r) (hz : z.1 ∈ Ioo (c+r) (d-r)) :
    w.1 ∈ Ioo c d := by
  have ha := (norm_fst_le (z-w)).trans_lt ((near h).trans_le hn)
  rw [Prod.fst_sub,Real.norm_eq_abs,abs_lt] at ha
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem WeakTime.derivative (h : WeakTime c d F G) (hf : Integrable F) (hg : Integrable G)
    (hn : 1 / ((n:ℝ)+1) ≤ r) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (c+r) (d-r)) :
    time (lsvMollify n F) z = lsvMollify n G z := by
  have hh := h.planar hf hg (reflectedKernelTest n z) (by
    intro x
    refine (closure_minimal (s := Function.support (scalarTestSection
      (reflectedKernelTest n z) x : ℝ → ℝ)) (t := Icc (z.1-r) (z.1+r)) ?_
      isClosed_Icc).trans (Icc_subset_Ioo (by linarith [hz.1]) (by linarith [hz.2]))
    intro t ht
    have ha := (norm_fst_le (z-(t,x))).trans_lt ((near (n := n) (w := (t,x)) (z := z) ht).trans_le hn)
    rw [Prod.fst_sub,Real.norm_eq_abs,abs_lt] at ha
    exact ⟨by linarith,by linarith⟩)
  simp only [reflectedKernelTest_derivative,mul_neg,integral_neg,neg_neg] at hh
  rw [time,lsvMollify_derivative_kernel n F hf z (1,0),← hh,lsvMollify_eq_right,convolution_def]
  rfl

end InteriorFlow

end
end LSV.Calibration.CIR
