/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ConditionalFirst
import LSV.Calibration.CIR.ProfileVariation

/-!
# An integrable common majorant for the two spatial translations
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

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}


def variationCost (z : ℝ × ℝ) :=
  ((|P.ν-1|+2)*1+reg.moment (U.M z))+(U.X z+U.I z)+U.toll 2 z

def translationWeight (r s : ℝ) (z : ℝ × ℝ) := U.smallMass r z+s*U.variationCost z

theorem cost_meas : Measurable U.variationCost :=
  (((measurable_const.add (reg.measurable.comp U.M_meas)).add
    ((U.energy.row_meas .price).add (U.energy.row_meas .factor))).add (U.toll_meas 2))

theorem translationWeight_meas (r s : ℝ) : Measurable (U.translationWeight r s) :=
  (U.smallMass_meas r).add (measurable_const.mul U.cost_meas)

theorem cost_lower (z : ℝ × ℝ) : 1+reg.moment (U.M z)+U.X z+U.F.q.score z^2 ≤ U.variationCost z ∧
    (|P.ν-1|+1)+U.M z+U.I z ≤ U.variationCost z := by
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hy : 0 ≤ U.I z := U.energy.row_positive _ _
  simp only [variationCost,toll,sq_abs,mul_one]
  constructor <;> nlinarith [abs_nonneg (P.ν-1),reg.dominates (U.M z)]

theorem cost_pos (z : ℝ × ℝ) : 0 < U.variationCost z := by
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hm := reg.nonnegative (show 0 ≤ U.M z from (Physical.mean_pos _ _).le)
  exact lt_of_lt_of_le (by positivity) (U.cost_lower z).1

theorem small_pos (r : ℝ) (hz : z.1 ∈ Ioc 0 D.T) : 0 ≤ U.smallMass r z := by
  apply integral_nonneg
  exact indicator_nonneg fun y _ => div_nonneg (U.h.nonnegative _) (U.F.q.positive _ hz _).le

theorem translationWeight_pos (r : ℝ) (hs : 0 < s) (hz : z.1 ∈ Ioc 0 D.T) : 0 ≤ U.translationWeight r s z :=
  add_nonneg (U.small_pos r hz) (mul_nonneg hs.le (U.cost_pos z).le)

theorem translationWeight_lower (r : ℝ) (hs : 0 < s) (z : ℝ × ℝ) :
    U.smallMass r z + s*(1+reg.moment (U.M z)+U.X z+U.F.q.score z^2) ≤ U.translationWeight r s z :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (U.cost_lower z).1 hs.le)

theorem translationWeight_budget (hm : P.ν ≤ m) (hr : 0 < r)
    (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))
    (hb : Budget U.law (U.toll 2) K) :
    Budget U.law (U.translationWeight r (r^P.ν))
      (D.T*ballConstant P D.T m * r^P.ν + r^P.ν *
        (((|P.ν-1|+2)*mass D.T m + momentCost reg P μ D.T m)+(U.N+U.N)+K)) :=
  (U.window_budget hm hr).add (((((U.one_budget.scale (by positivity : 0 ≤ |P.ν-1|+2)).add
    (U.conditional_cost hi)).add (U.energy_budget.1.add U.energy_budget.2)).add hb).scale
      (rpow_nonneg hr.le _))
end Quadratic.Construction
end
end LSV.Calibration.CIR
