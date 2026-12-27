/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Envelope
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Local uniform convergence and termwise differentiation
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
variable {r t y : ℝ} {F G : ℕ → ℝ × ℝ → ℝ}

structure Good (r : ℝ) (F : ℕ → ℝ × ℝ → ℝ) : Prop where
  meas : ∀ n, Measurable (F n)
  cont : ∀ n t y, -1 < t → 0 < y → ContinuousAt (F n) (t,y)
  bound : ∀ n t y, -1 < t → 0 < y → ‖F n (t,y)‖ ≤ (1/2)^n * L r y

def sumF (F : ℕ → ℝ × ℝ → ℝ) (w : ℝ × ℝ) := ∑' n, F n w

namespace Good
variable (h : Good r F)
include h

theorem measurable : Measurable (sumF F) := Measurable.tsum h.meas

theorem summable (ht : -1 < t) (hy : 0 < y) : Summable (fun n => F n (t,y)) :=
  .of_norm_bounded (summable_geometric_two.mul_right (L r y)) (fun n => h.bound n t y ht hy)

theorem estimate (ht : -1 < t) (hy : 0 < y) : |sumF F (t,y)| ≤ 2 * L r y := by
  rw [← Real.norm_eq_abs]
  have hs := (h.summable ht hy).norm
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  have hi := hs.tsum_le_tsum (fun n => h.bound n t y ht hy)
    (summable_geometric_two.mul_right (L r y))
  rwa [summable_geometric_two.tsum_mul_right,tsum_geometric_two] at hi

theorem continuous (ht : -1 < t) (hy : 0 < y) : ContinuousAt (sumF F) (t,y) := by
  let S := {w : ℝ × ℝ | -1 < w.1 ∧ 0 < w.2 ∧ L r w.2 < L r y+1}
  have hw : S ∈ 𝓝 (t,y) := by
    have hL : ContinuousAt (fun w : ℝ × ℝ => L r w.2) (t,y) :=
      (contL r hy).comp (f := Prod.snd) (g := L r) continuous_snd.continuousAt
    exact inter_mem (continuous_fst.continuousAt (Ioi_mem_nhds ht))
      (inter_mem (continuous_snd.continuousAt (Ioi_mem_nhds hy))
        (hL (Iio_mem_nhds (lt_add_one _))))
  apply ContinuousOn.continuousAt _ hw
  refine continuousOn_tsum (f := F) (fun n w h' =>
    (h.cont n _ _ h'.1 h'.2.1).continuousWithinAt)
    (summable_geometric_two.mul_right (L r y+1)) ?_
  intro n w h'
  exact (h.bound n _ _ h'.1 h'.2.1).trans
    (mul_le_mul_of_nonneg_left h'.2.2.le (by positivity))

theorem time (g : Good r G) (ht : -1 < t) (hy : 0 < y)
    (D : ∀ n (z : ℝ), HasDerivAt (fun v => F n (v,y)) (G n (z,y)) z) :
    HasDerivAt (fun v => sumF F (v,y)) (sumF G (t,y)) t :=
  hasDerivAt_tsum_of_isPreconnected (g := fun n v => F n (v,y))
    (g' := fun n z => G n (z,y)) (summable_geometric_two.mul_right (L r y))
    isOpen_Ioi isPreconnected_Ioi (fun n z _ => D n z)
    (fun n z hz => g.bound n z y hz hy) ht (h.summable ht hy) ht

theorem space (g : Good r G) (ht : -1 < t) (hy : 0 < y)
    (D : ∀ n (z : ℝ), 0 < z → HasDerivAt (fun v => F n (t,v)) (G n (t,z)) z) :
    HasDerivAt (fun v => sumF F (t,v)) (sumF G (t,y)) y := by
  have hn : {z | 0 < z ∧ L r z < L r y+1} ∈ 𝓝 y :=
    inter_mem (Ioi_mem_nhds hy) ((contL r hy) (Iio_mem_nhds (lt_add_one _)))
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n v => F n (t,v))
    (g' := fun n z => G n (t,z)) (summable_geometric_two.mul_right (L r y+1))
    isOpen_Ioo isPreconnected_Ioo (fun n z hz => D n z (hs hz).1) ?_
    hab (h.summable ht hy) hab
  intro n z hz
  exact (g.bound n t z ht (hs hz).1).trans
    (mul_le_mul_of_nonneg_left (hs hz).2.le (by positivity))

end Good

end Powers

end
end LSV.Interval.Corollaries
