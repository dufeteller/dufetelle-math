/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Sweep

/-!
# Separable interior probes with arbitrary Borel parameter cutoffs
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Axis
variable (i : Axis)


def tensor (s : Set (ℝ × ℝ)) (f : ℝ → ℝ) (z : Cylinder) :=
  s.indicator (fun _ => f (i.sweep z).2) (i.sweep z).1

@[simp] theorem tensor_sweep (s : Set (ℝ × ℝ)) (f : ℝ → ℝ) (z : Cylinder) :
    i.tensor s f (i.sweep z) = s.indicator (fun _ => f z.2) z.1 := by
  simp only [tensor,twice]

variable {r R : ℝ} {s : Set (ℝ × ℝ)}

theorem inside (hr : 0 < r) (ht : r ≤ D.T) (hR : r ≤ R)
    (hs : MeasurableSet s) (hsub : s ⊆ i.panel D r R)
    {f : ℝ → ℝ} (hc : Continuous f) (hf : tsupport f ⊆ Ioo (i.left r R) R) :
    Interior D (i.tensor s f) := by
  have hp : Function.support f ⊆ Icc (i.left r R) R :=
    (subset_tsupport _).trans (hf.trans Ioo_subset_Icc_self)
  have he : i.tensor s f = ((fun z => (i.sweep z).1) ⁻¹' s).indicator
      (fun z => f (i.sweep z).2) := by
    funext z
    by_cases hz : (i.sweep z).1 ∈ s <;> simp [tensor,indicator,hz]
  rw [he]
  refine ⟨(hc.measurable.comp i.sweep.measurable.snd).indicator (i.sweep.measurable.fst hs),
    ?_,r,R,hr,ht,hR,?_⟩
  · obtain ⟨C,hC⟩ := (isCompact_Icc (a := i.left r R) (b := R)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 0,fun z => ?_⟩
    by_cases hz : (i.sweep z).1 ∈ s
    · rw [indicator_of_mem (show z ∈ (fun w => (i.sweep w).1) ⁻¹' s from hz)]
      by_cases hy : (i.sweep z).2 ∈ Icc (i.left r R) R
      · exact (hC _ hy).trans (le_max_left ..)
      rw [Function.support_subset_iff'.mp hp _ hy,abs_zero]
      exact le_max_right ..
    rw [indicator_of_notMem (show z ∉ (fun w => (i.sweep w).1) ⁻¹' s from hz),abs_zero]
    exact le_max_right ..
  intro z hz
  have hm := Function.mem_support.mp hz
  have h₁ : (i.sweep z).1 ∈ s := by
    by_contra hn
    exact hm (indicator_of_notMem (show z ∉ (fun w => (i.sweep w).1) ⁻¹' s from hn) _)
  have h₂ : f (i.sweep z).2 ≠ 0 := by
    simpa only [indicator_of_mem (show z ∈ (fun w => (i.sweep w).1) ⁻¹' s from h₁)] using hm
  rw [← i.twice z,i.box_eq]
  exact ⟨hsub h₁,hp h₂⟩

def probe (hr : 0 < r) (ht : r ≤ D.T) (hR : r ≤ R)
    (hs : MeasurableSet s) (hsub : s ⊆ i.panel D r R)
    (φ : scalarCompactTests) (hf : tsupport (φ : ℝ → ℝ) ⊆ Ioo (i.left r R) R) :
    Probe D i where
  f := i.tensor s φ
  df := i.tensor s (deriv (φ : ℝ → ℝ))
  left := i.inside hr ht hR hs hsub φ.property.1.continuous hf
  right := i.inside hr ht hR hs hsub (φ.property.1.continuous_deriv (by simp))
    (tsupport_deriv_subset.trans hf)
  derivative := by
    have hh := φ.property.1.differentiable (by simp)
    intro t x y _
    cases i
    · change HasDerivAt (fun z => s.indicator (fun _ => φ z) (t.val,y))
        (s.indicator (fun _ => deriv (φ : ℝ → ℝ) x) (t.val,y)) x
      by_cases h : (t.val,y) ∈ s
      · simpa only [indicator_of_mem h] using! (hh x).hasDerivAt
      simp only [indicator_of_notMem h]
      exact hasDerivAt_const _ _
    change HasDerivAt (fun z => s.indicator (fun _ => φ z) (t.val,x))
      (s.indicator (fun _ => deriv (φ : ℝ → ℝ) y) (t.val,x)) y
    by_cases h : (t.val,x) ∈ s
    · simpa only [indicator_of_mem h] using! (hh y).hasDerivAt
    simp only [indicator_of_notMem h]
    exact hasDerivAt_const _ _

end Axis

end
end LSV.Calibration.CIR
