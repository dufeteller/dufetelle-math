/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingPulse

/-!
# Centering under the actual price marginal at every date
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


def average (t : ℝ) := ∫ x, base (t,x)*pulse t x
def weight (t x : ℝ) := (pulse t x - average t)/64

theorem average_meas : Measurable average :=
  (Wave.base_meas.mul pulse_meas).stronglyMeasurable.integral_prod_right'.measurable

theorem weight_meas : Measurable (fun z : Pt => weight z.1 z.2) :=
  (pulse_meas.sub (average_meas.comp measurable_fst)).div_const _

theorem band_length (t : ℝ) : volume.real (band t) = 4*width t := by
  rw [band,Real.volume_real_Icc,max_eq_left (by linarith [(width_small t).1])]
  ring

theorem core_length (t : ℝ) : volume.real (core t) = 2*width t := by
  rw [core,Real.volume_real_Icc,max_eq_left (by linarith [(width_small t).1])]
  ring

theorem pulse_integrable (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => base (t,x)*pulse t x) := by
  refine ((gaussian_prob ht).1.mul_const 3).mono'
    ((Wave.base_meas.comp (measurable_const.prodMk measurable_id)).mul
      (pulse_cont t).measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hp := (base_pos ht.1 x).le
  rw [Real.norm_of_nonneg (mul_nonneg hp (pulse_pos t x))]
  exact mul_le_mul_of_nonneg_left (pulse_le _ _) hp

theorem average_range (ht : t ∈ Icc (0:ℝ) 1) : average t ∈ Icc 0 (12*width t) := by
  refine ⟨integral_nonneg (fun x => mul_nonneg (base_pos ht.1 x).le (pulse_pos _ _)),?_⟩
  have : IsFiniteMeasure (volume.restrict (band t)) := by unfold band; infer_instance
  rw [average,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := band t) (fun x hx =>
    by rw [pulse_zero hx,mul_zero])]
  have hh := integral_mono ((pulse_integrable ht).integrableOn (s := band t)) (integrable_const 3)
    (fun x => (mul_le_of_le_one_left (pulse_pos _ _) (gaussian_le ht.1 x)).trans (pulse_le _ _))
  rw [setIntegral_const,band_length,smul_eq_mul] at hh
  linarith

theorem weight_range (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    -(width t)/4 ≤ weight t x ∧ weight t x ≤ 1/16 := by
  obtain ⟨hl,hu⟩ := average_range ht
  rw [weight]
  constructor <;> linarith [pulse_pos t x,pulse_le t x,(width_small t).1]

theorem weight_core (ht : t ∈ active) (hx : x ∈ core t) : 1/128 ≤ weight t x := by
  have h₀ : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2.le⟩
  rw [weight,pulse_core ht hx,sine]
  linarith [(average_range h₀).2,(width_small t).2,neg_one_le_sin (x/span t^3)]

theorem centered (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => base (t,x)*weight t x) ∧ (∫ x, base (t,x)*weight t x) = 0 := by
  have hh : (fun x => base (t,x)*weight t x) =
      fun x => (base (t,x)*pulse t x-base (t,x)*average t)/64 := by
    funext x
    unfold weight
    ring
  obtain ⟨hi,hi'⟩ := gaussian_prob ht
  rw [hh]
  refine ⟨((pulse_integrable ht).sub (hi.mul_const _)).div_const _,?_⟩
  rw [integral_div,integral_sub (pulse_integrable ht) (hi.mul_const _),
    integral_mul_const,hi',one_mul,average,sub_self,zero_div]

end Coupling

end
end LSV.Calibration.CIR
