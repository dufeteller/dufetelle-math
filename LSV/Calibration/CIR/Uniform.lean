/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Action

/-!
# Global bounds for the conditional generator from compact support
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

open V5 (Regular dx dy priceTest factorTest)
open scoped BoundedContinuousFunction
variable (D : Market) (m : ℕ)

/-- The factor can be large, but multiplication by y preserves compact support. -/
def timesY (φ : smoothCompactTests) : smoothCompactTests :=
  ⟨fun p => p.2 * φ p,contDiff_snd.mul φ.property.1,φ.property.2.mul_left⟩

theorem tilt_times_M (φ : smoothCompactTests) (w : Inputs ι) :
    A.M w * A.tilt (boundedTest φ) w = A.mean (boundedTest (timesY φ)) w := by
  rw [tilt,mul_div_cancel₀ _ (A.M_pos w).ne']
  rfl

theorem tilt_factor (φ : smoothCompactTests) (w : Inputs ι) :
    A.M w * A.tilt (factorTest φ) w =
      (2:ℝ)⁻¹ * A.mean (boundedTest (timesY (dy (dy φ)))) w := by
  rw [tilt,mul_div_cancel₀ _ (A.M_pos w).ne',mean,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change (A.slice w).u y * (y * ((2:ℝ)⁻¹ * dy (dy φ) (w.2.2,y))) =
    (2:ℝ)⁻¹ * ((A.slice w).u y * (y * dy (dy φ) (w.2.2,y)))
  ring

theorem mixed_bound (φ : smoothCompactTests) (w : Inputs ι) {a K : ℝ} (ha : a ≤ K) :
    ‖√(a*A.M w) * A.tilt (boundedTest φ) w‖ ≤
      |K| * ‖boundedTest φ‖ + ‖boundedTest (timesY φ)‖ := by
  have hp := A.M_pos w
  have he : √(a*A.M w) ≤ |K| + A.M w := by
    apply (sqrt_le_left (by positivity)).mpr
    have hu := mul_le_mul_of_nonneg_right (ha.trans (le_abs_self K)) hp.le
    nlinarith [mul_nonneg (abs_nonneg K) hp.le,sq_nonneg (A.M w),sq_nonneg |K|]
  rw [norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (A.tilt_bound _ _) (abs_nonneg _)) ?_
  rw [← Real.norm_of_nonneg hp.le,← norm_mul,A.tilt_times_M]
  exact A.mean_bound ..

def envelope (P : Parameters) (D : Market) (φ : smoothCompactTests) :=
  ‖P.κ*P.θ‖ * ‖boundedTest (dy φ)‖ +
  ‖-P.κ‖ * ‖boundedTest (timesY (dy φ))‖ +
  ‖P.σ^2‖ * (‖(2:ℝ)⁻¹‖ * ‖boundedTest (timesY (dy (dy φ)))‖) +
  |D.H.hi| * ‖priceTest φ‖ +
  ‖P.σ‖ * (|D.H.hi| * ‖boundedTest (dy (dx φ))‖ + ‖boundedTest (timesY (dy (dx φ)))‖)

/-- Uniform in the dual vector and temperature. Dependence on the
particular test is retained for the subsequent tightness argument. -/
theorem generator_bound (φ : smoothCompactTests) (z : A.Site D) :
    ‖A.generator D m φ z‖ ≤ envelope A.P D φ := by
  let w := A.point D m z
  let a := D.a (z.1,z.2.2)
  let r := D.ρ (z.1,z.2.2)
  have ha : a ∈ Icc D.H.lo D.H.hi := D.H.bounds _ (Ioc_subset_Icc_self z.1.2) _
  have hr : ‖r‖ ≤ 1 := (D.bound _ (Ioc_subset_Icc_self z.1.2) _).trans D.strict.le
  unfold generator envelope
  dsimp only
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (A.mean_bound ..) (norm_nonneg _)
  · rw [mul_assoc,A.tilt_times_M,norm_mul]
    exact mul_le_mul_of_nonneg_left (A.mean_bound ..) (norm_nonneg _)
  · rw [mul_assoc,A.tilt_factor,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (A.mean_bound ..) (norm_nonneg _)) (norm_nonneg _)
  · rw [norm_mul,Real.norm_of_nonneg (D.H.positive.trans_le ha.1).le]
    exact mul_le_mul (ha.2.trans (le_abs_self _)) (A.tilt_bound ..) (norm_nonneg _) (abs_nonneg _)
  · rw [mul_assoc (_ * A.P.σ),norm_mul,norm_mul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hr) (A.mixed_bound _ _ ha.2)
      (norm_nonneg _) (norm_nonneg _)

end Stage

end
end LSV.Calibration.CIR
