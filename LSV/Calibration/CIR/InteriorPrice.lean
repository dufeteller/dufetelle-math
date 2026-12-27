/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTime

/-!
# Price derivatives of the clipped density and half flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}


abbrev xClip (c d : ℝ) := U.clip c d U.F.q.score
abbrev jClip (c d : ℝ) := U.clip c d (fun z => U.J z/2)

theorem clip_deriv (H : Interior D c d)
    (h : ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ
      (fun x => U.F.q.q (t,x)*f (t,x)) (fun x => U.F.q.q (t,x)*g (t,x))) :
    WeakPrice (U.clip c d f) (U.clip c d g) := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h] with t ht
  by_cases hu : t ∈ Icc c d
  · have hm (x : ℝ) : (t,x) ∈ slab (Icc c d) := hu
    simp only [clip,indicator_of_mem (hm _)]
    exact ht ⟨H.pos.trans_le hu.1,hu.2.trans H.le⟩
  have hm (x : ℝ) : (t,x) ∉ slab (Icc c d) := hu
  simp only [clip,indicator_of_notMem (hm _)]
  exact .smooth_line contDiff_const fun _ => hasDerivAt_const _ _

theorem clipped_price (H : Interior D c d) :
    WeakPrice (U.qClip c d) (U.xClip c d) := by
  apply U.clip_deriv H
  have h := ((D.target P).scalar_regular U.F.equation U.F.q).w11
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at h
  filter_upwards [h] with t ht
  simp only [mul_one]
  exact ht.2.2

theorem clipped_flux (H : Interior D c d) :
    WeakPrice (U.jClip c d) (U.tClip c d) := by
  apply U.clip_deriv H
  filter_upwards [Score.TimeScore.flux_derivative (D.target P) U.F.q U.F.equation U.score] with t ht
  have hw : SectionDerivative univ (fun _ => 1/2) (fun _ => 0) :=
    .smooth_line contDiff_const fun _ => hasDerivAt_const _ _
  change SectionDerivative univ (fun x => U.F.q.q (t,x)*U.J (t,x))
    (fun x => U.F.q.q (t,x)*(2*U.β (t,x))) at ht
  refine (hw.mul ht).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;> ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
