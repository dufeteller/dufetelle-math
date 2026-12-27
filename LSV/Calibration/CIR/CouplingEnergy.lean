/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingScores

/-!
# Identifying the weighted energy on physical sections
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


def cost (ν : ℝ) (z : Pt) (y : ℝ) :=
  y/(1+y) * (y*U ν z y / M ν z.1 z.2 * H ν z.1 z.2 y ^ 2 +
    y*U ν z y * g ν z.1 z.2 y ^ 2)

def D (ν : ℝ) (z : Pt) := ∫ y, cost ν z y ∂ray

theorem cost_meas (ν : ℝ) : Measurable (Function.uncurry (cost ν)) := by
  have hw : Measurable (fun z : Pt × ℝ => weight z.1.1 z.1.2) := weight_meas.comp measurable_fst
  have hc : Measurable (fun z : Pt × ℝ => change z.1.1 z.1.2) := change_meas.comp measurable_fst
  have hh := width_meas
  have hu : Measurable (fun z : Pt × ℝ => U ν z.1 z.2) := U_meas ν
  have hl : Measurable (fun z : Pt × ℝ => layer ν z.1.1 z.2) := by
    unfold layer relative Layer.shrink
    fun_prop
  unfold Function.uncurry cost H g M ratio norm
  fun_prop

theorem D_meas (ν : ℝ) : Measurable (D ν) :=
  (cost_meas ν).stronglyMeasurable.integral_prod_right'.measurable

include hν ht

theorem cost_nonneg (x : ℝ) (hy : 0 < y) : 0 ≤ cost ν (t,x) y := by
  have hp := U_pos hν ht x hy
  have hm := mul_pos hν.1 (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (norm_range ht x).1)
  simp only [cost,M]
  positivity

theorem D_nonneg (x : ℝ) : 0 ≤ D ν (t,x) := integral_nonneg_of_ae
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => cost_nonneg hν ht x hy)

theorem identification (x : ℝ) (hy : 0 < y) :
    cost ν (t,x) y = y/(1+y) * Wave.rootCost ν (U ν) (t,x) y := by
  have hp := U_pos hν ht x hy
  have hm : 0 < M ν t x := mul_pos hν.1 (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (norm_range ht x).1)
  have he : Wave.hRoot (U ν) (t,x) y ^ 2 = y*U ν (t,x) y/M ν t x := by
    rw [Wave.hRoot,(conditional_mean hν _ _).2,sq_sqrt (div_pos (mul_pos hy hp) hm).le]
  have hf : y^ν*Wave.vRoot ν (U ν) (t,x) y ^ 2 = y*U ν (t,x) y := by
    rw [Wave.vRoot,Layer.relative,sq_sqrt (by positivity),← mul_assoc,← rpow_add hy,
      show ν+(1-ν)=1 by ring,rpow_one]
  rw [Wave.rootCost,(horizontal hν ht x hy).deriv,(vertical hν ht x hy).deriv,cost]
  simp only [div_pow,mul_pow,he]
  congr 1
  linear_combination -(g ν t x y)^2 * hf

end Coupling

end
end LSV.Calibration.CIR
