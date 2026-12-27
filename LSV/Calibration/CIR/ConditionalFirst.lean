/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.UniformCost
import LSV.Calibration.CIR.DynamicSecond
import LSV.Calibration.CIR.OccupationCost

/-!
# Weighted conditional first moments from the exact factor marginal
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


theorem conditional_first (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Budget U.law U.M (D.T^m*(D.T*WeakSolution.firstBudget P μ)) := by
  let f := Physical.first U.h.p
  have hf : Integrable f (D.model P).base := U.h.weighted_density.1.integral_prod_left
  have he : ∀ᵐ z ∂(D.model P).base, ‖z.1^m*(U.F.q.q z*U.M z)‖ ≤ D.T^m*f z := by
    filter_upwards [U.h.first_eq,Sequence.Limit.dates D P] with z hz ht
    have hh := U.F.q.positive _ ht z.2
    have hp : 0 < U.M z := Physical.mean_pos _ _
    change f z = U.F.q.q z*U.M z at hz
    rw [hz,Real.norm_of_nonneg (by have := ht.1; positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 _) (by positivity)
  have hg := hf.const_mul (D.T^m)
  have hn := hg.mono' ((measurable_fst.pow_const m).mul
    (U.F.q.measurable.mul U.M_meas)).aestronglyMeasurable he
  rw [Sequence.base_plane] at hn
  refine ⟨(U.paid_plane _).1.mpr hn,?_⟩
  rw [(U.paid_plane _).2,← Sequence.base_plane D P]
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le hg he).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (U.solution.cylinder_linear U.core hi) (pow_nonneg D.pos.le _)

def momentCost (reg : Regime) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (T : ℝ) (m : ℕ) :=
  T^m*(T*reg.bound P μ)

theorem conditional_cost (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ))) :
    Budget U.law (fun z => reg.moment (U.M z)) (momentCost reg P μ D.T m) := by
  cases reg with
  | quadratic => exact U.conditional_second hi
  | linear _ => exact U.conditional_first hi

end Quadratic.Construction
end
end LSV.Calibration.CIR
