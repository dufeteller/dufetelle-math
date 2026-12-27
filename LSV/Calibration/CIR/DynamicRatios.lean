/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicProfiles
import LSV.Calibration.CIR.DynamicPositive

/-!
# Ratios of the projected masses and their comparison with the first scale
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


def multiplier (P : Parameters) (n : ℕ) : Multiplier where
  w y := θ P.ν n y/y
  B := C P.ν/radius n
  meas := (SmoothCut.meas _ _).div measurable_id
  pos := div_pos (SmoothCut.pos _) (radius_pos _)
  bound y hy := by
    have hh := SmoothCut.level_bounds P.positive n hy
    exact ⟨div_nonneg hh.1.1 hy.le,(div_le_iff₀ hy).mpr hh.2.1⟩

abbrev biased := U.S (multiplier P n)
abbrev dBiased := U.dS (multiplier P n)
def ratio (z : ℝ × ℝ) := U.layer n z/U.ℒ z
def response (z : ℝ × ℝ) := U.dBiased n z/U.biased n z

theorem biased_eq (hz : U.h.Fibre z) : U.biased n z = U.layer n z / U.M z := by
  rw [layer,← integral_div]
  apply integral_congr_ae
  filter_upwards [hz.horizontal,ae_restrict_mem measurableSet_Ioi] with y he hy
  have hp : 0 < y := hy
  dsimp only [density,multiplier]
  rw [he]
  unfold M
  field_simp

theorem ratio_meas : Measurable (U.ratio n) := (U.layer_meas n).div U.ℒ_meas
theorem response_meas : Measurable (U.response n) :=
  (U.dS_meas _).div (U.S_meas _)

structure Values (U : Construction D P μ m reg) (z : ℝ × ℝ) : Prop where
  fibre : U.h.Fibre z
  profile : ∃ Q : Profile P.ν,
    Q.M = U.M z ∧ Q.I = U.I z ∧ (∀ j, SmoothCut.L Q j = U.layer j z) ∧
    ∀ j, SmoothCut.U Q j = U.nearZero j z

theorem values : ∀ᵐ z ∂(D.model P).base, U.Values z :=
  (U.h.fibres.and U.profile_values).mono fun _ hz => ⟨hz.1,hz.2⟩

theorem paid_values : ∀ᵐ z ∂U.law, U.Values z :=
  U.F.paid_ac.ae_le (U.F.prices_ac.ae_le U.values)

theorem layer_bounds (hz : U.Values z) :
    U.layer n z ∈ Ioc 0 (C P.ν) ∧ U.ℒ z ≤ 3*U.layer n z ∧
    U.layer n z ≤ 3*C P.ν/radius n*U.ℒ z := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  have hl := SmoothCut.L_reference Q n
  rw [he,he,U.layer_zero] at hl
  refine ⟨⟨by linarith [hl.1,(U.ℒ_bounds hz.fibre).1],?_⟩,hl⟩
  rw [← he]
  exact (SmoothCut.L_bounds Q n).2

theorem ratio_bounds (hz : U.Values z) :
    U.ratio n z ∈ Icc (1/3) (3*C P.ν/radius n) := by
  have hp := (U.ℒ_bounds hz.fibre).1
  obtain ⟨_,hl,hu⟩ := U.layer_bounds n hz
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr hu⟩

theorem biased_pos (hz : U.Values z) : 0 < U.biased n z := by
  rw [U.biased_eq n hz.fibre]
  exact div_pos (U.layer_bounds n hz).1.1 (Physical.mean_pos _ _)

theorem ratio_eq (hz : U.Values z) : U.ratio n z = U.biased n z/U.biased 0 z := by
  have hh : 0 < U.M z := Physical.mean_pos _ _
  rw [U.biased_eq n hz.fibre,U.biased_eq 0 hz.fibre,U.layer_zero,ratio]
  field_simp

theorem ratio_zero (hz : U.Values z) : U.ratio 0 z = 1 :=
  div_self (U.ℒ_bounds hz.fibre).1.ne'

theorem reciprocal (hz : U.Values z) : (U.biased n z)⁻¹ ≤ 3*U.burden z := by
  have hh : 0 < U.M z := Physical.mean_pos _ _
  have hx := (U.ℒ_bounds hz.fibre).1
  have hy := (U.layer_bounds n hz).1.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (U.burden_lower hz.fibre).1 (by norm_num))
  rw [U.biased_eq n hz.fibre,U.first_eq hz.fibre,inv_div,inv_div]
  field_simp
  simpa only [mul_comm _ (3:ℝ)] using (U.layer_bounds n hz).2.1

end Quadratic.Construction
end
end LSV.Calibration.CIR
