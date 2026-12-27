/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxLimit
import LSV.Calibration.V5.Current

/-!
# The physical mean and size-biased density agree with the V5 flux convention
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder point)
namespace Physical

def marginal (p : Cylinder → ℝ) (tx : ℝ × ℝ) := ∫ y, p (tx,y) ∂ray

def first (p : Cylinder → ℝ) := Calibration.moment (ν := ray) p Prod.snd

def mean (p : Cylinder → ℝ) := completedConditionalMoment (ν := ray) p Prod.snd

def tilted (p : Cylinder → ℝ) := Calibration.flux (ν := ray) p Prod.snd (marginal p)

def variance (D : Market) (p : Cylinder → ℝ) (z : Cylinder) := D.a z.1*z.2 / mean p z.1

theorem mean_measurable {p : Cylinder → ℝ} (hp : Measurable p) : Measurable (mean p) :=
  completedConditionalMoment_measurable _ _ hp measurable_snd

theorem mean_pos (p : Cylinder → ℝ) (tx : ℝ × ℝ) : 0 < mean p tx :=
  completedConditionalMoment_positive _ _ _

theorem variance_measurable (D : Market) {p : Cylinder → ℝ} (hp : Measurable p) :
    Measurable (variance D p) :=
  ((D.H.measurable.comp measurable_fst).mul measurable_snd).div
    ((mean_measurable hp).comp measurable_fst)

theorem variance_pos (D : Market) (p : Cylinder → ℝ) {z : Cylinder}
    (ht : z.1.1 ∈ Icc 0 D.T) (hy : 0 < z.2) : 0 < variance D p z :=
  div_pos (mul_pos (D.H.positive.trans_le (D.H.bounds _ ht _).1) hy) (mean_pos _ _)

theorem calibrated_eq (D : Market) (P : Parameters) (p : Cylinder → ℝ) :
    (D.data P).calibrated p = tilted p := by
  funext z
  let a := (D.data P).scale.c z.1
  have ha : 0 < a := (D.data P).scale.positive z.1
  change z.2/a*p z / ((∫ y, y/a*p (z.1,y) ∂ray) / marginal p z.1) =
    z.2*p z / ((∫ y, y*p (z.1,y) ∂ray) / marginal p z.1)
  simp_rw [div_mul_eq_mul_div,integral_div]
  rw [div_right_comm _ a (marginal p z.1),div_div_div_cancel_right₀ ha.ne']

end Physical


end
end LSV.Calibration.CIR
