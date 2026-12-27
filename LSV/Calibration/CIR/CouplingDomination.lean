/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingEnergy

/-!
# An integrable product majorant at each date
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


def envelope (ν t y : ℝ) :=
  gamma ν y*y^2 + thin ν (width t) y*y^2/(width t)^2
def amplitude (ν K : ℝ) := 512*level K/ν
def surcharge (ν K t : ℝ) := (band t).indicator (fun _ => amplitude ν K / width t)
def charge (ν K t x : ℝ) := 4 + surcharge ν K t x
def constant (ν : ℝ) := 2*(ν*(ν+1))

include hν

theorem envelope_mass (t : ℝ) : Integrable (envelope ν t) ray ∧
    (∫ y, envelope ν t y ∂ray) = constant ν := by
  obtain ⟨hi,hi'⟩ := gamma_second hν.1
  obtain ⟨hj,hj'⟩ := second hν.1 (width_small t).1
  refine ⟨hi.add (hj.div_const _),?_⟩
  unfold envelope
  rw [integral_add hi (hj.div_const _),integral_div,hj',hi',mul_div_cancel_right₀ _
    (pow_ne_zero _ (width_small t).1.ne'),constant]
  ring

theorem constant_pos : 0 < constant ν := by have := hν.1; unfold constant; positivity

theorem amplitude_nonneg (K : ℝ) : 0 ≤ amplitude ν K :=
  div_nonneg (mul_nonneg (by norm_num) (level_nonneg K)) hν.1.le

theorem charge_pos (K t x : ℝ) : 0 < charge ν K t x := by
  have hh : 0 ≤ surcharge ν K t x :=
    indicator_nonneg (fun _ _ => div_nonneg (amplitude_nonneg hν K) (width_small t).1.le) _
  exact add_pos_of_pos_of_nonneg (by norm_num) hh

include ht

theorem horizontal_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (x : ℝ) (hy : 0 < y) :
    y^2*U ν (t,x) y/M ν t x * H ν t x y^2 ≤
      surcharge ν K t x * envelope ν t y := by
  by_cases hx : x ∈ band t
  · have hh := mul_le_mul_of_nonneg_left (x_bound hν ht hk hK x hy)
      (div_pos (mul_pos (pow_pos hy 2) (gamma_pos hν.1 hy)) hν.1).le
    rw [surcharge,indicator_of_mem hx]
    apply le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
    · simp only [U,M]
      ring
    simp only [expense,amplitude,envelope,thin,layer]
    have := (width_small t).1
    have := hν.1
    field_simp
    ring
  simp [surcharge,hx,H,change_zero hx]

theorem dominates (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (x : ℝ) (hy : 0 < y) :
    ‖cost ν (t,x) y‖ ≤ charge ν K t x * envelope ν t y := by
  have he : y^2*U ν (t,x) y * g ν t x y^2 ≤ 4 * envelope ν t y := by
    have hh := mul_le_mul_of_nonneg_left (y_bound hν ht x hy)
      (mul_pos (pow_pos hy 2) (gamma_pos hν.1 hy)).le
    simp only [U,envelope,thin,layer] at *
    exact le_trans (le_of_eq (by ring)) (hh.trans (le_of_eq (by ring)))
  have hp := U_pos hν ht x hy
  have hm : 0 < M ν t x := mul_pos hν.1
    (lt_of_lt_of_le (by norm_num) (norm_range ht x).1)
  rw [Real.norm_of_nonneg (cost_nonneg hν ht _ hy),cost,charge,add_mul,add_comm (4*_)]
  apply le_trans _ (add_le_add (horizontal_bound hν ht hk hK x hy) he)
  dsimp only
  apply le_trans (mul_le_mul_of_nonneg_right (show y/(1+y) ≤ y from
    div_le_self hy.le (by linarith)) (by positivity))
  exact le_of_eq (by ring)

theorem D_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (x : ℝ) :
    Integrable (cost ν (t,x)) ray ∧ D ν (t,x) ≤ charge ν K t x * constant ν := by
  obtain ⟨hi,hi'⟩ := envelope_mass hν t
  have hh := hi.const_mul (charge ν K t x)
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).mono
    fun _ hy => dominates hν ht hk hK x hy
  have hm : Measurable (cost ν (t,x)) :=
    (cost_meas ν).comp (measurable_const.prodMk measurable_id)
  refine ⟨hh.mono' hm.aestronglyMeasurable he,?_⟩
  have hu := norm_integral_le_of_norm_le hh he
  rw [Real.norm_eq_abs,integral_const_mul,hi'] at hu
  exact (le_abs_self _).trans hu

end Coupling

end
end LSV.Calibration.CIR
