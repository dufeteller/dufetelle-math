/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentCoarse
import LSV.Calibration.CIR.CommonConfinement

/-!
# The reciprocal coarse mass from confinement and factor dissipation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open scoped ContDiff
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ}

def control (z : ℝ × ℝ) (y : ℝ) :=
  2 * expenseAt .quadratic (z,y) * U.h.p (z,y)

def controlMean (z : ℝ × ℝ) := (∫ y, U.control z y ∂ray) / U.F.q.q z

theorem control_int :
    Integrable (fun z => U.control z.1 z.2) (D.model P).cylinder := by
  simpa only [control,mul_assoc] using U.expense_int.const_mul 2

theorem coarse_bound (hz : U.h.Fibre z) (hi : Integrable (U.control z) ray) :
    U.M z / U.ℒ z ≤ U.controlMean z + (U.ℒ z)⁻¹ := by
  have hc : Integrable (fun y => 2 * |2+y^2| * U.h.conditional (z,y)) ray := by
    refine (hi.div_const (U.F.q.q z)).congr (ae_of_all _ fun y => ?_)
    exact mul_div_assoc ..
  have hh := (integral_product_bound (U.weight_integrable hz).1 hc
    hz.moment.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hp : 0 < y := hy
      have hn := hz.nonnegative y
      refine ⟨mul_nonneg (Mode.weighted.bounds hp).1.le hn,by positivity,?_⟩
      change (y * U.h.conditional (z,y))^2 ≤
        y/(1+y) * U.h.conditional (z,y) * (2 * |2+y^2| * U.h.conditional (z,y))
      rw [abs_of_pos (by positivity : 0 < 2+y^2)]
      have he : y^2 ≤ y/(1+y) * (2*(2+y^2)) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+y)]
        nlinarith [mul_nonneg hp.le (sq_nonneg (y-1))]
      convert mul_le_mul_of_nonneg_right he (sq_nonneg (U.h.conditional (z,y))) using 1 <;> ring)).2
  rw [hz.average] at hh
  have he : U.controlMean z = ∫ y, 2 * |2+y^2| * U.h.conditional (z,y) ∂ray := by
    rw [controlMean,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_div_assoc ..)
  rw [he]
  have hl := (U.ℒ_bounds hz).1
  change U.M z^2 ≤ U.ℒ z * _ at hh
  field_simp
  nlinarith [sq_nonneg (U.M z-1)]

end Quadratic.Construction
end
end LSV.Calibration.CIR
