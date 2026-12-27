/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RemoveLarge

/-!
# Price translations on a finite interval at fixed time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

def shiftDistance (d x : ℝ) :=
  (A.slice (t,v,x)).distance (A.slice (t,v,x+d))

theorem shiftDistance_measurable (d : ℝ) : Measurable (A.shiftDistance t v d) := by
  have hm := A.fibre_measurable t v
  have hh := continuous_abs.measurable.comp (hm.sub (hm.comp ((measurable_fst.add_const d).prodMk measurable_snd)))
  have hi := (hh.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable
  simp only [Function.comp_def,Pi.sub_apply] at hi
  exact hi

theorem shiftDistance_integrable (d a b : ℝ) :
    IntegrableOn (A.shiftDistance t v d) (Ioc a b) := by
  apply Integrable.of_bound (A.shiftDistance_measurable t v d).aestronglyMeasurable 2
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (Slice.distance_nonneg _ _)).trans_le
    (Slice.distance_le_two _ _)

theorem local_translation {r L a b d : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hab : a ≤ b) (hd : d ∈ Icc 0 1)
    (hi : IntegrableOn (fun x => A.X (t,v,x)) (Ioc a (b+1)))
    (ht : IntegrableOn (fun x => (A.slice (t,v,x)).tailError r L) (Ioc a (b+1))) :
    (∫ x in Ioc a b, A.shiftDistance t v d x) ≤
      2*(∫ x in Ioc a (b+1), (A.slice (t,v,x)).tailError r L) +
      4*L/r*(d*((b-a)+(∫ x in Ioc a (b+1), A.X (t,v,x))/(4*A.U.mode.w r))) := by
  obtain ⟨hj,hb⟩ := A.root_linear t v hr hab hd hi
  have hp (x : ℝ) := (A.slice (t,v,x)).tailError_nonneg r hL
  obtain ⟨hu,he⟩ := Window.shift_bound hab hp ht hd
  have hs : Ioc a b ⊆ Ioc a (b+1) := Ioc_subset_Ioc_right (by linarith)
  have hk := ht.mono_set hs
  have hf := setIntegral_mono_set ht (ae_of_all _ hp) (ae_of_all _ hs)
  have hh := integral_mono (A.shiftDistance_integrable t v d a b)
    ((hk.fun_add hu).fun_add (hj.const_mul (4*L/r)))
    (fun x => (A.slice (t,v,x)).truncate (A.slice (t,v,x+d)) hr hL)
  rw [integral_add (hk.fun_add hu) (hj.const_mul _),integral_add hk hu,integral_const_mul] at hh
  exact hh.trans (add_le_add (by linarith only [hf,he])
    (mul_le_mul_of_nonneg_left hb (by positivity)))

end Stage

end
end LSV.Calibration.CIR
