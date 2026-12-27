/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionFibre

/-!
# Vanishing derivative of the mass and the improved turn estimate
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}

variable {c B H : ℝ}


theorem unit_derivative : U.dS unitWeight =ᵐ[U.law] (fun _ => 0) := by
  apply U.F.paid_ac.ae_le
  apply U.F.prices_ac.ae_le
  have hh := U.h.fibres
  rw [Sequence.base_plane] at hh ⊢
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (U.dS_meas unitWeight) measurable_const)).mpr
  filter_upwards [U.section_derivative unitWeight,Measure.ae_ae_of_ae_prod hh] with t ht he
  obtain ⟨f,hf,hc,_,hd⟩ := ht.line
  have hu : f = fun _ => 1 := Measure.eq_of_ae_eq (hf.trans (he.mono fun _ hx =>
    U.unit_mass hx)) hc continuous_const
  rw [hu] at hd
  exact hd.mono fun x hx => hx.unique (hasDerivAt_const _ _)

theorem turn_dispersion (hc : 0 < c) (hd : U.Dispersion c) :
    ∀ᵐ z ∂U.law, |U.turn 0 z| ≤ √(c*C P.ν) * √(U.ℒ z) * U.scale z := by
  filter_upwards [U.dispersion_control hd,U.unit_derivative,U.slope_bound (testWeight P 0),
    U.ae_fibres] with z hh he hb hz
  have hp := SmoothCut.pos P.ν
  have ht := (U.ℒ_bounds hz).1
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hs := zero_lt_one.trans_le (U.scale_bounds z).1
  have h₁ : U.X z ≤ U.scale z^2 :=
    (sqrt_le_iff.mp (U.scale_bounds z).2.2.1).2
  rw [turn,he,sub_zero]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt ht.le]
  refine hb.trans ?_
  change U.Z 0 z*(C P.ν*U.X z) ≤ _
  refine (mul_le_mul hh.2 (mul_le_mul_of_nonneg_left h₁ hp.le)
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem gate_mixed (hz : U.h.Fibre z) :
    |U.mix 0 z|/√(U.M z) ≤ 3*C P.ν*√(U.ℒ z) := by
  have hh := (U.cross_bounds 0 hz).2.2
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hp := (U.ℒ_bounds hz).1
  have hc := SmoothCut.pos P.ν
  have he := (U.first_bounds hz).2
  rw [U.first_eq hz,div_le_one hm] at he
  rw [div_le_iff₀ (sqrt_pos_of_pos hm)]
  rw [U.layer_zero] at hh
  refine hh.trans ?_
  rw [mul_assoc (3*C P.ν)]
  exact mul_le_mul_of_nonneg_left (le_trans (sq_sqrt hp.le).symm.le
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (sqrt_nonneg _)))
    (by positivity)
end Quadratic.Construction
end
end LSV.Calibration.CIR
