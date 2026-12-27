/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Prefactor

/-!
# Product estimate for the compensated price row on each segment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}


theorem line_shift (hi : Integrable (fun v => W (t,v)) S.space)
    (hx : x ∈ Icc (-S.K) S.K) (hu : u ∈ Icc (-S.K) S.K) (b : ℝ) :
    Strip.line (fun z => W z + b) t x u = Strip.line W t x u + |x-u| * b := by
  have hh := hi.mono_measure (show volume.restrict (uIcc x u) ≤ S.space from
    Measure.restrict_mono (uIcc_subset_Icc hx hu) le_rfl)
  have : IsFiniteMeasure (volume.restrict (uIcc x u)) := by unfold uIcc; infer_instance
  unfold Strip.line
  rw [integral_add hh (integrable_const b),integral_const,smul_eq_mul,Measure.real,
    Measure.restrict_apply_univ,← Measure.real]
  rcases le_total x u with h|h
  · rw [uIcc_of_le h,volume_real_Icc,max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [uIcc_of_ge h,volume_real_Icc,max_eq_left (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h)]

theorem row_product (a b : ℝ) (v w : ℝ × ℝ) :
    Strip.sq (a • v-b • w) ≤ 2*(a-b)^2*Strip.sq v + 2*b^2*Strip.sq (v-w) := by
  simp only [Strip.sq,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  nlinarith only [sq_nonneg ((a-b)*v.1-b*(v.1-w.1)),sq_nonneg ((a-b)*v.2-b*(v.2-w.2))]

theorem BoundedRow.endpoint (h : BoundedRow c S B) (L : F.Limit) (r : ℝ)
    (hz : z ∈ S.box) :
    Strip.sq (L.coefficient c z - L.cut r z • prefactor c z) ≤ B*L.defect r z := by
  rw [coefficient,← sub_smul]
  refine le_trans (b := Strip.sq (prefactor c z) * L.defect r z) ?_
    (mul_le_mul_of_nonneg_right (h.range _ hz) (sq_nonneg _))
  simp only [Strip.sq,defect,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact le_of_eq (by ring)

def overhead (P : Parameters) (r : ℝ) := (1+bonus P.ν)/r

theorem overhead_pos (P : Parameters) (hr : 0 < r) : 0 < overhead P r := by
  have := bonus_pos P.positive
  unfold overhead
  positivity

theorem BoundedRow.motion (h : BoundedRow c S B) (hr : 0 < r)
    (hx : (t,x) ∈ S.box) (hu : (t,u) ∈ S.box) (hf : L.Fibre (t,u))
    (hi : Integrable (fun v => W (t,v)) S.space)
    (hd : (L.cut r (t,x) - L.cut r (t,u))^2 ≤ |x-u| * Strip.line W t x u) :
    Strip.sq (L.cut r (t,x) • prefactor c (t,x) - L.cut r (t,u) • prefactor c (t,u)) ≤
      2*B*|x-u| * Strip.line (fun z => W z + overhead P r) t x u := by
  rw [line_shift hi hx.2 hu.2]
  refine (row_product ..).trans ?_
  have h₁ := mul_le_mul hd (h.range _ hx) (Strip.sq_nonnegative _) ((sq_nonneg _).trans hd)
  have h₂ := mul_le_mul (hf.cut_bound hr) (h.lip t x u hx hu)
    (Strip.sq_nonnegative _) (overhead_pos P hr).le
  simp only [overhead]
  linarith only [h₁,h₂]
end Limit

end Sequence

end
end LSV.Calibration.CIR
