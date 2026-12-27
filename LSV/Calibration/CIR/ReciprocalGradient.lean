/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReciprocalVariance
import LSV.Calibration.CIR.DynamicCentered

/-!
# Centred logarithmic gradients with the inverse first moment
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
variable (n : ℕ)

theorem mass_derivative : U.dS unitWeight =ᵐ[U.law] (fun _ => 0) := by
  apply U.F.paid_ac.ae_le
  apply U.F.prices_ac.ae_le
  have hh := U.h.fibres
  rw [Sequence.base_plane] at hh ⊢
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (U.dS_meas unitWeight) measurable_const)).mpr
  filter_upwards [U.section_derivative unitWeight,Measure.ae_ae_of_ae_prod hh] with t ht he
  obtain ⟨f,hf,hc,_,hd⟩ := ht.line
  have hu : f = fun _ => 1 := Measure.eq_of_ae_eq (hf.trans (he.mono fun _ hx =>
    by simpa only [S,density,unitWeight,one_mul] using! hx.biased.2)) hc continuous_const
  rw [hu] at hd
  exact hd.mono fun x hx => hx.unique (hasDerivAt_const _ _)


def logSlope (z : ℝ × ℝ) := U.dS (invWeight n) z / U.R n z

theorem logSlope_meas : Measurable (U.logSlope n) :=
  (U.dS_meas _).div (U.S_meas _)

/-- Estimate (83) for the actual price derivative on the weighted law. -/
theorem estimate_eighty_three (hr : ∀ᵐ z ∂U.law, U.Reverse z) :
    ∀ᵐ z ∂U.law, U.logSlope n z ^ 2 ≤ (U.M z*U.reverse z-1)*U.X z := by
  filter_upwards [U.F.paid_ac.ae_le (U.F.prices_ac.ae_le U.data_rows),hr,U.mass_derivative]
    with z hh hi he
  obtain ⟨hz,hx⟩ := hh
  obtain ⟨hv,hb⟩ := U.normalized_variance n hz hi
  have ha := ((U.differential_row (invWeight n) hz hx).1.div_const (U.R n z))
  have hc := (U.differential_row unitWeight hz hx).1
  let f (y : ℝ) := U.differential (invWeight n) (z,y)/U.R n z-U.differential unitWeight (z,y)
  have hf : Integrable f ray := ha.sub hc
  have hg : (∫ y, f y ∂ray) = U.logSlope n z := by
    unfold f
    rw [integral_sub ha hc,integral_div]
    change U.dS (invWeight n) z / U.R n z - U.dS unitWeight z = _
    rw [he,sub_zero]
    rfl
  rw [← hg]
  refine (integral_product_bound hv hx hf.aestronglyMeasurable ?_).2.trans
    (mul_le_mul_of_nonneg_right hb (U.energy.row_positive _ _))
  filter_upwards with y
  rw [U.charge_eq,variation]
  refine ⟨by positivity,by positivity,le_of_eq ?_⟩
  simp only [f,differential,unitWeight]
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
