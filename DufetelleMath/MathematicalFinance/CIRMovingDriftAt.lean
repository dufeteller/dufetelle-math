/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms

/-! Price coefficients of the affine transport, the rank correction and
the price test. The price test score is the band score minus the density
score, i.e. the negative of the localization score in the manuscript. -/

open MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

/-- Only the affine transport requires a price derivative in the
zeroth-order diagonal bound. -/
structure CIRMovingDriftAt (B : ℝ) where
  D : ℝ → ℝ
  c : ℝ → ℝ
  score : ℝ → ℝ
  smooth_D : ContDiff ℝ 1 D
  smooth_c : ContDiff ℝ 1 c
  measurable_score : Measurable score
  bound_D : ∀ x, |D x| + |deriv D x| ≤ B
  bound_c : ∀ x, |c x| + |deriv c x| ≤ B
  bound_score : ∀ x, |score x| ≤ B

variable {B ν rate : ℝ} (d : CIRMovingDriftAt B) (hν : 1 < ν) (hr : 0 < rate)
  (μ : Measure (ℝ × ℝ))

namespace CIRMovingDriftAt

include d in
theorem nonneg : 0 ≤ B := (abs_nonneg _).trans (d.bound_score 0)

theorem abs_D (x : ℝ) : |d.D x| ≤ B :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (d.bound_D x)

theorem abs_c (x : ℝ) : |d.c x| ≤ B :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (d.bound_c x)

include hν in
theorem rank_inverse_bound (x : ℝ) : |ν/2*d.c x| ≤ ν/2*B := by
  have hp := zero_lt_one.trans hν
  rw [abs_mul,abs_of_nonneg (show 0 ≤ ν/2 by positivity)]
  exact mul_le_mul_of_nonneg_left (d.abs_c x) (by positivity)

include hν in
theorem rank_direct_bound (x : ℝ) : |d.D x - ν/2*d.c x| ≤ B+ν/2*B := by
  exact (abs_sub _ _).trans (add_le_add (d.abs_D x) (d.rank_inverse_bound hν x))

include hν in
theorem affine_constant_bound (x : ℝ) : |ν*d.c x| ≤ ν*B := by
  have hp := zero_lt_one.trans hν
  rw [abs_mul,abs_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left (d.abs_c x) hp.le

include hν hr in
theorem affine_linear_bound (x : ℝ) : |(rate/ν)*d.D x-rate*d.c x| ≤ rate/ν*B+rate*B := by
  have hp := zero_lt_one.trans hν
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ rate/ν by positivity),abs_of_nonneg hr.le]
  exact add_le_add (mul_le_mul_of_nonneg_left (d.abs_D x) (by positivity))
    (mul_le_mul_of_nonneg_left (d.abs_c x) hr.le)

end CIRMovingDriftAt

variable {b : ℝ → ℝ} (hb : Measurable b) (hB : ∀ x, |b x| ≤ B)

include hB in
private theorem norm_price_lift_le_ae :
    ∀ᵐ z ∂μ, ‖b z.1‖ ≤ B := by
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z.1

/-- A price multiplier on a fixed product pivot. -/
noncomputable def cirMovingPriceMap : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  boundedRealLpMultiplier (hb.comp measurable_fst).aestronglyMeasurable (norm_price_lift_le_ae μ hB)

theorem cirMovingPriceMap_ae (f : Lp ℝ 2 μ) :
    cirMovingPriceMap μ hb hB f =ᵐ[μ] fun z => b z.1*f z :=
  boundedRealLpMultiplier_ae (hb.comp measurable_fst).aestronglyMeasurable
    (norm_price_lift_le_ae μ hB) f

theorem norm_cirMovingPriceMap_le : ‖cirMovingPriceMap μ hb hB‖ ≤ B :=
  norm_boundedRealLpMultiplier_le (hb.comp measurable_fst).aestronglyMeasurable
    ((abs_nonneg _).trans (hB 0)) (norm_price_lift_le_ae μ hB)

end DufetelleMath.MathematicalFinance
