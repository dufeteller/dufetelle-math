/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTelescope
import LSV.Calibration.CIR.SmallBall

/-!
# Time-weighted small ball probabilities of the constructed laws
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

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable {s t : ℝ}


def ballConstant (P : Parameters) (T : ℝ) (m : ℕ) :=
  exp 1*(P.σ^2*P.d T/2)^(-P.ν)*T^((m:ℝ)-P.ν)

theorem ball_pos (P : Parameters) {T : ℝ} (ht : 0 < T) (m : ℕ) :
    0 < ballConstant P T m := by
  have := P.hs
  unfold ballConstant Parameters.d
  positivity

theorem small_ball (hm : P.ν ≤ m) (ht : t ∈ Ioc 0 D.T) (hs : 0 < s) :
    t^U.F.m * ((U.h.ν t : Measure (ℝ × ℝ)).map Prod.snd).real (Iio s) ≤
      ballConstant P D.T m * s^P.ν := by
  let a := P.σ^2 * P.d D.T/2
  have ha : 0 < a := div_pos (mul_pos (sq_pos_of_pos P.hs) (exp_pos _)) (by norm_num)
  have he := U.solution.factor_transition U.core ht
  have h₀ := ht.1
  have hl : a*t ≤ P.c t := P.c_lower ht.1.le ht.2
  have hh : ((U.h.ν t : Measure (ℝ × ℝ)).map Prod.snd).real (Iio s) ≤
      exp 1 * ((a*t)^(-P.ν)*(1/s)^(-P.ν)) := by
    refine (he.small_ball hs).trans (mul_le_mul_of_nonneg_left
      ((he.upper_tail (by positivity)).trans ?_) (exp_pos _).le)
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) hl
      (neg_nonpos.mpr P.positive.le)) (by positivity)
  rw [U.power]
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg h₀.le _)).trans ?_
  calc
    _ = exp 1 * a^(-P.ν) * t^((m:ℝ)-P.ν) * s^P.ν := by
      rw [mul_rpow ha.le h₀.le,one_div,inv_rpow hs.le,rpow_neg hs.le,inv_inv,
        sub_eq_add_neg,rpow_add h₀,rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow h₀.le ht.2 (sub_nonneg.mpr hm)) (by positivity))
      (by positivity)

def smallMass (s : ℝ) (z : ℝ × ℝ) :=
  ∫ y, (Iio s).indicator (fun v => U.h.conditional (z,v)) y ∂ray

theorem smallMass_meas (s : ℝ) : Measurable (U.smallMass s) :=
  (U.h.conditional_measurable.indicator
    (measurable_snd (measurableSet_Iio (a := s)))).stronglyMeasurable.integral_prod_right'.measurable

theorem smallMass_bounds (s : ℝ) (hz : U.h.Fibre z) : U.smallMass s z ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (indicator_nonneg (fun _ _ => hz.nonnegative _)),
    (integral_mono (hz.density.indicator measurableSet_Iio) hz.density
      (by intro y; by_cases h : y ∈ Iio s <;> simp [h,hz.nonnegative y])).trans_eq hz.mass⟩

theorem smallMass_int (s : ℝ) : Integrable (U.smallMass s) U.law := by
  refine U.one_budget.integrable.mono' (U.smallMass_meas s).aestronglyMeasurable ?_
  filter_upwards [U.ae_fibres] with z hz
  have hh := U.smallMass_bounds s hz
  exact (Real.norm_of_nonneg hh.1).trans_le hh.2

end Quadratic.Construction
end
end LSV.Calibration.CIR
