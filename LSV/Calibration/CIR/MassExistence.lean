/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassFamily

/-!
# Strong existence for a CIR factor from a positive moment at the initial date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Extension

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {K : ℝ≥0} {b : ℝ}

theorem square_of_high (hb : 2 ≤ b) (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)) := by
  refine ((integrable_const (1:ℝ)).add hi).mono'
    (measurable_snd.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hy] with z hz
  change ‖z.2^2‖ ≤ 1 + z.2^b
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total z.2 1 with h|h
  · exact (pow_le_one₀ hz h).trans (le_add_of_nonneg_right (rpow_nonneg hz _))
  rw [← Real.rpow_two]
  exact (rpow_le_rpow_of_exponent_le h hb).trans (le_add_of_nonneg_left one_pos.le)

/-- Theorem 3 of the English CIR paper. The initial factor can vanish. No
inverse moment, conditional tail hypothesis or regularity beyond (H), (R)
and (R′) is required. Uniqueness concerns a fixed conditional mean. -/
theorem theorem_three.{u} (D : Market) (P : Parameters) (hr : D.Spatial K)
    (hb : max 3 (1+1/P.ν) < b)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    StrongCalibration.{u} D P μ := by
  obtain ⟨R⟩ := Truncated.orders P.positive hb
  obtain ⟨m,hm⟩ := exists_nat_ge (max P.ν (2*(R.k:ℝ)))
  obtain ⟨hν,hk⟩ := max_le_iff.mp hm
  have hm' : (2:ℝ) ≤ m := by linarith [R.large]
  have hs := square_of_high (by linarith [R.high]) hy hi
  obtain ⟨B,_,J,hJ,F,_,h⟩ := Regularization.select_quadratic P D hr
    (by exact_mod_cast hm' : 2 ≤ m) hx hy hs
  refine F.strong hr hx hs hν (by linarith) (F.absorb hJ h ?_)
  intro ε hε
  obtain ⟨C,hC⟩ := F.estimate_seventy_seven R hr hx hy hi hν hk ε hε
  exact ⟨C,fun n => (le_abs_self _).trans (hC n)⟩

end Extension

end
end LSV.Calibration.CIR
