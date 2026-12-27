/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootField

/-!
# Integrate the price derivative along a segment before averaging in the factor
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem Mode.monotone (m : Mode) {r y : ℝ} (hr : 0 < r) (hy : r ≤ y) :
    m.w r ≤ m.w y := by
  cases m with
  | plain => exact le_rfl
  | weighted =>
    have := hr.trans_le hy
    rw [w,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem segment_square {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) :
    (f a - f b)^2 ≤ (b-a)*(∫ x in Ioc a b, g x^2) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab] at he
  have hi : IntegrableOn (fun x => g x^2) (Ioc a b) := (hc.pow 2).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hh := (integral_product_bound (integrable_const 1) hi hc.aestronglyMeasurable
    (ae_of_all _ fun x => ⟨zero_le_one,sq_nonneg _,by simp⟩)).2
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_one,he] at hh
  rwa [sub_sq_comm] at hh

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem gradient_segment (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioc a b, A.gradientCost t v (x,y)) =
      4*A.U.mode.w y*(∫ x in Ioc a b, (A.rootSlope t v (x,y))^2) ∧
    0 ≤ ∫ x in Ioc a b, A.gradientCost t v (x,y) := by
  refine ⟨?_,integral_nonneg (fun _ => A.gradientCost_nonneg t v _ hy)⟩
  rw [← integral_const_mul]
  rfl

theorem root_segment {a b r y : ℝ} (hr : 0 < r) (hab : a ≤ b) (hy : 0 < y) :
    let S := A.slice (t,v,a)
    let R := A.slice (t,v,b)
    4*A.U.mode.w r*S.tiltGapSquare R r y ≤ (b-a)*∫ x in Ioc a b, A.gradientCost t v (x,y) := by
  intro S R
  obtain ⟨he,hp⟩ := A.gradient_segment t v a b hy
  by_cases h : y ∈ Ici r
  · rw [Slice.tiltGapSquare,indicator_of_mem h,he]
    have hh : (S.h y-R.h y)^2 ≤ (b-a)*(∫ x in Ioc a b, A.rootSlope t v (x,y)^2) :=
      segment_square (f := fun x => (A.horizontal t v).root x y) hab
        (A.rootSlope_continuous t v hy) (fun x => (A.horizontal t v).root_diff x hy)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (A.U.mode.monotone hr h) (by norm_num : (0:ℝ) ≤ 4))
      hh (sq_nonneg _) (mul_nonneg (by norm_num) (A.U.mode.bounds hy).1.le)).trans_eq ?_
    ring
  rw [Slice.tiltGapSquare,indicator_of_notMem h,mul_zero]
  exact mul_nonneg (sub_nonneg.mpr hab) hp

theorem gradient_integrable {a b : ℝ}
    (hi : IntegrableOn (fun x => A.X (t,v,x)) (Ioc a b)) :
    Integrable (A.gradientCost t v) ((volume.restrict (Ioc a b)).prod ray) := by
  refine (integrable_prod_iff (A.gradientCost_measurable t v).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => (A.gradient_integral t v x).1,hi.congr (ae_of_all _ fun x => ?_)⟩
  dsimp only
  rw [← (A.gradient_integral t v x).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (Real.norm_of_nonneg (A.gradientCost_nonneg t v x hy)).symm

theorem root_motion {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hi : IntegrableOn (fun x => A.X (t,v,x)) (Ioc a b)) :
    let S := A.slice (t,v,a)
    let R := A.slice (t,v,b)
    4*A.U.mode.w r*(S.rootDistance R r)^2 ≤ (b-a)*∫ x in Ioc a b, A.X (t,v,x) := by
  intro S R
  have hh := A.gradient_integrable t v hi
  have hl := (S.tiltGapSquare_integrable R r).const_mul (4*A.U.mode.w r)
  have he := integral_mono_ae hl (hh.integral_prod_right.const_mul (b-a))
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => A.root_segment t v hr hab hy)
  rw [integral_const_mul,integral_const_mul,← integral_prod_symm _ hh,integral_prod _ hh] at he
  have hp : 0 ≤ ∫ y, S.tiltGapSquare R r y ∂ray :=
    integral_nonneg (fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
  rw [Slice.rootDistance,sq_sqrt hp]
  exact he.trans_eq (congrArg ((b-a)*·)
    (integral_congr_ae (ae_of_all _ fun x => (A.gradient_integral t v x).2)))

end Stage
end
end LSV.Calibration.CIR
