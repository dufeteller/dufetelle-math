/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingDomination
import LSV.Calibration.CIR.CouplingSignal

/-!
# Uniform integrated root energy, including the time weight in (1.3)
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


def cap (A t : ℝ) (x : ℝ) := (band t).indicator (fun _ => A / width t) x
def daily (ν t : ℝ) := ∫ x, base (t,x)*D ν (t,x)

theorem weighted_integrable {F : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable F)
    (hA : 0 ≤ a) (hp : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ B+cap a t x) :
    Integrable (fun x => base (t,x)*F x) ∧ (∫ x, base (t,x)*F x) ≤ B+4*a := by
  obtain ⟨hi,hi'⟩ := gaussian_prob ht
  have hw := (width_small t).1
  have hj : Integrable (cap a t) :=
    (integrableOn_const (C := a/width t) (show volume (band t) ≠ ⊤ from
      (isCompact_Icc.measure_lt_top).ne)).integrable_indicator measurableSet_Icc
  have hh : (∫ x, cap a t x) = 4*a := by
    unfold cap
    rw [integral_indicator (show MeasurableSet (band t) from measurableSet_Icc),setIntegral_const,band_length,smul_eq_mul]
    field_simp
  have he : ∀ᵐ x, ‖base (t,x)*F x‖ ≤ base (t,x)*B + cap a t x := by
    filter_upwards with x
    have hu := (base_pos ht.1 x).le
    rw [Real.norm_of_nonneg (mul_nonneg hu (hp x))]
    apply (mul_le_mul_of_nonneg_left (hb x) hu).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      (indicator_nonneg (fun _ _ => div_nonneg hA hw.le) _) (gaussian_le ht.1 x))
  have hk : Integrable (fun x => base (t,x)*B + cap a t x) := (hi.mul_const _).add hj
  refine ⟨hk.mono' (((Wave.base_meas.comp (measurable_const.prodMk measurable_id)).mul
    hm).aestronglyMeasurable) he,?_⟩
  have hu := norm_integral_le_of_norm_le hk he
  rw [Real.norm_eq_abs,integral_add (hi.mul_const _) hj,hh,integral_mul_const,hi',one_mul] at hu
  exact (le_abs_self _).trans hu

include hν

theorem daily_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => base (t,x)*D ν (t,x)) ∧
    daily ν t ≤ 4*constant ν+4*(amplitude ν K*constant ν) := by
  have hp := constant_pos hν
  have ha := amplitude_nonneg hν K
  refine weighted_integrable ht (F := fun x => D ν (t,x))
    ((D_meas ν).comp (measurable_const.prodMk measurable_id))
    (by positivity) (D_nonneg hν ht) (fun x => ?_)
  apply (D_bound hν ht hk hK x).2.trans
  by_cases hx : x ∈ band t
  · simp only [charge,surcharge,cap,indicator_of_mem hx]
    exact le_of_eq (by ring)
  simp [charge,surcharge,cap,hx]

theorem weighted_energy :
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x, Integrable (cost ν (t,x)) ray) ∧
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => base (t,x)*D ν (t,x))) ∧
    IntegrableOn (fun t => t^2*daily ν t) (Icc (0:ℝ) 1) := by
  obtain ⟨K,hk,hK⟩ := Wave.cut_bound
  refine ⟨fun _ ht x => (D_bound hν ht hk hK x).1,
    fun _ ht => (daily_bound hν hk hK ht).1,?_⟩
  have hm : Measurable (daily ν) :=
    (Wave.base_meas.mul (D_meas ν)).stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const (4*constant ν+4*(amplitude ν K*constant ν))).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hp : 0 ≤ daily ν t := integral_nonneg (fun x =>
    mul_nonneg (base_pos ht.1 x).le (D_nonneg hν ht x))
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left hp (pow_le_one₀ ht.1 ht.2)).trans (daily_bound hν hk hK ht).2

end Coupling

end
end LSV.Calibration.CIR
