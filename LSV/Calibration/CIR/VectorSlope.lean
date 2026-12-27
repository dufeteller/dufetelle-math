/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SegmentCost

/-!
# The two-component squared derivative in the comparison criterion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Strip
variable (S : Strip D)


variable {S}

def Sections (S : Strip D) (A B : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ᵐ t ∂S.time,
    AbsolutelyContinuousOnInterval (fun x => (A (t,x)).1) (-S.K) S.K ∧
    AbsolutelyContinuousOnInterval (fun x => (A (t,x)).2) (-S.K) S.K ∧
    deriv (fun x => (A (t,x)).1) =ᵐ[S.space] (fun x => (B (t,x)).1) ∧
    deriv (fun x => (A (t,x)).2) =ᵐ[S.space] (fun x => (B (t,x)).2)

theorem sq_measurable : Measurable sq := by unfold sq; fun_prop

theorem Sections.estimate {A B : ℝ × ℝ → ℝ × ℝ} (h : S.Sections A B)
    (hm : Measurable B) (hi : Integrable (sq ∘ B) S.area) :
    ∀ᵐ t ∂S.time, ∀ x ∈ Icc (-S.K) S.K, ∀ z ∈ Icc (-S.K) S.K,
      sq (A (t,x) - A (t,z)) ≤ |x-z| * line (sq ∘ B) t x z := by
  filter_upwards [h,hi.prod_right_ae] with t ht hu x hx z hz
  have hb : Measurable (fun u => B (t,u)) := hm.comp (measurable_const.prodMk measurable_id)
  have h₁ : Integrable (fun u => (B (t,u)).1^2) S.space := by
    refine hu.mono' (hb.fst.pow_const _).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : Integrable (fun u => (B (t,u)).2^2) S.space := by
    refine hu.mono' (hb.snd.pow_const _).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hs : volume.restrict (uIcc x z) ≤ S.space := Measure.restrict_mono (uIcc_subset_Icc hx hz) le_rfl
  refine (add_le_add (segment_cost ht.1 ht.2.2.1 h₁ hx hz)
    (segment_cost ht.2.1 ht.2.2.2 h₂ hx hz)).trans_eq ?_
  rw [← mul_add,← integral_add (h₁.mono_measure hs) (h₂.mono_measure hs)]
  rfl

theorem line_scale {B : ℝ × ℝ → ℝ} (a t x z : ℝ) :
    line (fun w => a * B w) t x z = a * line B t x z :=
  integral_const_mul _ _

end Strip

end
end LSV.Calibration.CIR
