/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth localization in the preimage of a positive variance strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.V5
noncomputable section


open LSV.Interval (Point Cylinder)
open scoped ContDiff
namespace CIRLoading
namespace Change

variable {g : ℝ} {κ : Measure ℝ} [SFinite κ]

structure Weight (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  avoids : 0 ∉ tsupport w

namespace Weight
variable {w : ℝ → ℝ} (h : Weight w)
include h

theorem times {F : ℝ → ℝ} (hf : ∀ x : ℝ, x ≠ 0 → ContDiffAt ℝ ∞ F x) :
    Weight (fun x => w x * F x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, h.compact.mul_right,mt (@tsupport_mul_subset_left
    _ _ _ _ w F _) h.avoids⟩
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h.avoids] with x hx
    simp [hx]
  exact h.smooth.contDiffAt.mul (hf x hx)

theorem weighted (g : ℝ) : Weight (fun y => w y * jac g y) :=
  h.times (fun _ hx => contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero _ hx))

theorem inverse (g : ℝ) : Weight (fun y => w y * (-(y^2/g^2))) :=
  h.times (fun _ _ => by fun_prop)

theorem derivative : Weight (deriv w) :=
  ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,h.compact.deriv,fun hx => h.avoids (tsupport_deriv_subset hx)⟩

theorem bound (g r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, jac g x * |w x|^r ≤ C := by
  let F := fun x => jac g x * |w x|^r
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h.avoids] with x hx
      simp [F,hx,zero_rpow hr.ne']
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hx)).mul
      (h.smooth.continuous.abs.continuousAt.rpow_const (Or.inr hr.le))
  have hs : HasCompactSupport F := by
    apply HasCompactSupport.intro h.compact
    intro x hx
    simp [F,image_eq_zero_of_notMem_tsupport hx,zero_rpow hr.ne']
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  exact ⟨C,(norm_nonneg _).trans (hC 0),fun x => (le_abs_self _).trans (hC x)⟩

end Weight

theorem strip (hg : 0 < g) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (e : ℝ) :
    ∃ w, Weight w ∧ ∀ v ∈ Icc a b, w (reciprocal g v) = jac g v ^ e := by
  let l := reciprocal g b
  let u := reciprocal g a
  have hl : 0 < l := div_pos (sq_pos_of_pos hg) (ha.trans_le hb)
  have hu : l ≤ u := div_le_div_of_nonneg_left (sq_nonneg _) ha hb
  let χ : ContDiffBump u := ⟨u-l/2,u-l/4,by linarith, by linarith⟩
  have hc : Weight χ := by
    refine ⟨χ.contDiff,χ.hasCompactSupport,?_⟩
    rw [χ.tsupport_eq,Metric.mem_closedBall,Real.dist_eq]
    change ¬ |0-u| ≤ u-l/4
    linarith [neg_le_abs (0-u)]
  have hw : Weight (fun y => χ y * (y^2/g^2)^e) :=
    hc.times (fun x hx =>
      ((contDiffAt_id.pow 2).div contDiffAt_const (pow_ne_zero 2 hg.ne')).rpow
        contDiffAt_const (div_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hg.ne')))
  refine ⟨_,hw,fun v hv => ?_⟩
  have hv₀ := ha.trans_le hv.1
  have h₁ : l ≤ reciprocal g v := div_le_div_of_nonneg_left (sq_nonneg _) hv₀ hv.2
  have h₂ : reciprocal g v ≤ u := div_le_div_of_nonneg_left (sq_nonneg _) ha hv.1
  have hm : reciprocal g v ∈ Metric.closedBall u χ.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(u-l/2) ≤ _ ∧ _ ≤ u-l/2
    constructor <;> linarith
  rw [χ.one_of_mem_closedBall hm,one_mul,show reciprocal g v ^ 2/g^2 = jac g v by
    unfold reciprocal jac
    field_simp]

end Change
end CIRLoading

end
end LSV.Calibration.V5
