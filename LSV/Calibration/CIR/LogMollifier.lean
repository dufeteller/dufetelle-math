/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogDerivative

/-!
# Spatial mollification with a joint smooth parameter
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}


open ContinuousLinearMap

def smoothMass (N : ℕ) (Q : ℝ × ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) := mix N r (row Q z.1) z.2
def approx (N : ℕ) (Q : ℝ × ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) :=
  log (mean N r (row Q z.1) z.2)

theorem mix_shift (N : ℕ) (r : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    mix N r q x = ∫ y, kernel N r y*q (x-y) := by
  rw [mix,← integral_sub_left_eq_self (fun y => kernel N r y*q (x-y)) volume x]
  simp only [sub_sub_cancel]

theorem mass_smooth (hn : N ≠ 0) (hr : 0 < r)
    (hi : IsOpen I) (hq : ContDiffOn ℝ ∞ Q (slab I)) :
    ContDiffOn ℝ ∞ (smoothMass N Q r) (slab I) := by
  let G := fun z : ℝ × ℝ => fun y : ℝ => kernel N r y*Q (z.1,z.2-y)
  let F := fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.1.2-w.2)
  have hc : ContDiffOn ℝ ∞ (Function.uncurry G) ((slab I) ×ˢ univ) :=
    ((kernel_smooth _ _).comp contDiff_snd).contDiffOn.mul
      (hq.comp (f := F) (by unfold F; fun_prop) (fun _ hw => hw.1))
  have hs : IsOpen (slab I) := hi.preimage continuous_fst
  have hg (p : ℝ × ℝ) (y : ℝ) (_ : p ∈ slab I) (hy : y ∉ ball r 0) : G p y = 0 := by
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h => hy (support hn hr h))) _
  have ht := contDiffOn_convolution_right_with_param_comp (μ := volume)
    (n := ⊤) (lsmul ℝ ℝ) (v := fun _ => 0) contDiffOn_const hs
    isCompact_Icc hg (continuous_const.locallyIntegrable (f := fun _ : ℝ => (1:ℝ))) hc
  refine ht.congr (fun w _ => ?_)
  rw [smoothMass,mix_shift,convolution_def]
  simpa only [zero_sub,lsmul_apply,one_smul] using! (integral_neg_eq_self (G w) volume).symm

theorem Model.regular (A : Model I Q E) (hn : N ≠ 0) (hr : 0 < r)
    (hq : ContDiffOn ℝ ∞ Q (slab I)) (hz : z ∈ slab I) : ContDiffAt ℝ ∞ (approx N Q r) z := by
  have hi : IsOpen (slab I) := A.interior.preimage continuous_fst
  have hc := (mass_smooth hn hr A.interior hq).contDiffAt (hi.mem_nhds hz)
  have hp := mix_pos hn hr (A.continuous (t := z.1) hz).1 (fun x => A.pos (z.1,x) hz) z.2
  exact (hc.div_const (mass N r)).log (div_pos hp (mass_pos hn hr)).ne'

end LogApprox
end
end LSV.Calibration.CIR
