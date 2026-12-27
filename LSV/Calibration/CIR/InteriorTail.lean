/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorWeakType
import LSV.Calibration.CIR.InteriorSharp

/-!
# Tail of the quadratic data and mean-square bounds off the exceptional region
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

def tail (f : Field) (t : ℝ) : Field := fun z => if t < (f z)^2 then (f z)^2 else 0
def total (S : Set Pt) (f : Field) (t : ℝ) := ∫ z in S, tail f t z

theorem tail_bdd (hf : Bdd f) (t : ℝ) : Bdd (tail f t) := by
  obtain ⟨M,hM,hm⟩ := hf.sq.bound
  refine ⟨hf.sq.meas.ite (measurableSet_lt measurable_const hf.sq.meas) measurable_const,
    M,hM,fun w => ?_⟩
  unfold tail
  split
  · exact hm _
  simpa

theorem tail_range (f : Field) (t : ℝ) (z : Pt) : tail f t z ∈ Icc 0 (f z^2) := by
  unfold tail
  split <;> simp [sq_nonneg]

theorem total_pos (S : Set Pt) (f : Field) (t : ℝ) : 0 ≤ total S f t :=
  integral_nonneg fun _ => (tail_range ..).1

theorem tail_control {S : Set Pt} (hs : IsCompact S) (hf : Bdd f) (ht : 0 ≤ t) :
    (∫ w in S, f w^2) ≤ t*volume.real S + total S f t := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  have hh (w : Pt) : f w^2 ≤ t+tail f t w := by unfold tail; split <;> linarith
  have hi := on_compact (tail_bdd hf t) hs
  have he := integral_mono (on_compact hf.sq hs) ((integrable_const t).fun_add hi) hh
  rw [integral_add (integrable_const _) hi,setIntegral_const,smul_eq_mul,mul_comm _ t] at he
  exact he

theorem budget_outside {E : Set Pt} (h : Exceptional (tail f t) t E)
    (ht : 0 < t) (hf : Bdd f) (hz : z ∈ V5.Parabolic.cylinder (1/4)) (hr : 0 < r)
    (he : ¬ rect z r ⊆ E) : Budget f z r (√(2*t)) := by
  intro R hR
  have hp := hr.trans_le hR.1
  have hn : total (rect z R) f t < t*volume.real (rect z R) := by
    refine lt_of_not_ge fun hu => he ((rect_mono z hr hR.1).trans
      (h z R hp (by linarith [hR.2]) ?_ hu))
    exact center_mem hz hp hR.2
  have hh := tail_control (rect_compact z R) hf ht.le
  rw [sq_sqrt (by positivity)]
  rw [rect_measure _ hp] at hn hh
  unfold localCost
  linarith

end InteriorLp

end
end LSV.Calibration.CIR
