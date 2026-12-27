/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicFields

/-!
# The common weighted second moment of conditional means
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


theorem jensen (hz : U.h.Fibre z) (hi : Integrable (fun y => y^2*U.h.p (z,y)) ray) :
    U.F.q.q z * U.M z^2 ≤ ∫ y, y^2*U.h.p (z,y) ∂ray := by
  have hj : Integrable (fun y => y^2*U.h.conditional (z,y)) ray := by
    refine (hi.div_const (U.F.q.q z)).congr (ae_of_all _ fun y => ?_)
    exact mul_div_assoc ..
  have hb := (integral_product_bound hz.density hj hz.moment.aestronglyMeasurable
    (ae_of_all _ fun y => ⟨hz.nonnegative y,mul_nonneg (sq_nonneg _) (hz.nonnegative _),
      le_of_eq (by ring)⟩)).2
  rw [hz.mass,one_mul,hz.average] at hb
  simp only [Sequence.Limit.conditional,← mul_div_assoc,integral_div] at hb
  rw [mul_comm]
  exact (le_div_iff₀ hz.positive).mp hb

theorem M_meas : Measurable U.M := Physical.mean_measurable U.h.measurable

def secondCost (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (T : ℝ) (m : ℕ) :=
  T^m*(T*WeakSolution.secondBudget P μ)

theorem conditional_second (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    Budget U.law (fun z => U.M z^2) (secondCost P μ D.T m) := by
  obtain ⟨hj,hb⟩ := U.solution.cylinder_second U.core hi
  let G (z : ℝ × ℝ) := ∫ y, y^2*U.h.p (z,y) ∂ray
  have hg : Integrable G (D.model P).base := hj.integral_prod_left
  rw [integral_prod _ hj] at hb
  have he : ∀ᵐ z ∂(D.model P).base, ‖U.F.q.q z * (z.1^U.F.m * U.M z^2)‖ ≤ D.T^m*G z := by
    filter_upwards [U.h.fibres,hj.prod_right_ae,Sequence.Limit.dates D P] with z hz ht hs
    rw [U.power,Real.norm_of_nonneg
      (mul_nonneg hz.positive.le (mul_nonneg (pow_nonneg hs.1.le _) (sq_nonneg _))),mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _) (U.jensen hz ht)
      (mul_nonneg hz.positive.le (sq_nonneg _)) (pow_nonneg D.pos.le _)
  have hh := (hg.const_mul (D.T^m)).mono'
    (U.F.q.measurable.mul ((measurable_fst.pow_const U.F.m).mul
      (U.M_meas.pow_const 2))).aestronglyMeasurable he
  constructor
  · rw [law,(U.F.paid_transfer _).1,Sequence.prices,
      (Fisher.density_transfer U.F.q U.F.equation.1 _).1,← Sequence.base_plane D P]
    exact hh
  rw [law,(U.F.paid_transfer _).2,Sequence.prices,
    (Fisher.density_transfer U.F.q U.F.equation.1 _).2,← Sequence.base_plane D P]
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le (hg.const_mul (D.T^m)) he).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg D.pos.le _)

end Quadratic.Construction
end
end LSV.Calibration.CIR
