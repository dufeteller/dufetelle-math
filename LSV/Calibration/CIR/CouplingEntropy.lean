/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingIntegrated

/-!
# Uniform absolute entropy despite concentration near the factor boundary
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


def entropy (ν : ℝ) (z : Pt) := ∫ y, Layer.entropy ν (U ν z) y ∂ray

theorem ent_meas (ν : ℝ) :
    Measurable (fun z : Pt × ℝ => Layer.entropy ν (U ν z.1) z.2) := by
  have hh : Measurable (fun z : Pt × ℝ => U ν z.1 z.2) := U_meas ν
  unfold Layer.entropy Layer.relative
  fun_prop

include hν ht

theorem ratio_log (x : ℝ) (hy : 0 < y) : |log (ratio ν t x y)| ≤ 2 + cap 1 t x := by
  have hp := ratio_strict hν ht x hy
  have h₀ := log_le_sub_one_of_pos hp
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h₁
  have hh : (ratio ν t x y)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith [ratio_pos hν ht x hy]
  have hd := (width_small t).1
  have hw := abs_le.mp (weight_abs ht x)
  have he := layer_pos ν t y
  have hu : layer ν t y ≤ 1/width t := by
    rw [le_div_iff₀ hd,mul_comm]
    exact layer_bound hν t hy
  have hc : 0 ≤ cap 1 t x := indicator_nonneg (fun _ _ => by exact div_nonneg zero_le_one hd.le) _
  apply abs_le.mpr
  refine ⟨by linarith,?_⟩
  apply h₀.trans
  rw [ratio]
  by_cases hx : x ∈ band t
  · rw [cap,indicator_of_mem hx]
    nlinarith [hw.1,hw.2]
  have hv : weight t x ≤ 0 := by
    rw [weight,pulse_zero hx]
    linarith [(average_range ht).1]
  nlinarith [hw.1]

theorem entropy_point (x : ℝ) :
    Integrable (Layer.entropy ν (U ν (t,x))) ray ∧
    entropy ν (t,x) ≤ (2*ν+2+|log (Gamma ν)|)+cap 1 t x := by
  let c := 2+|log (Gamma ν)|+cap 1 t x
  have hh : ∀ᵐ y ∂ray, ‖Layer.entropy ν (U ν (t,x)) y‖ ≤
      U ν (t,x) y*y + U ν (t,x) y*c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := U_pos hν ht x hy
    rw [Layer.entropy,Real.norm_of_nonneg (mul_nonneg hu.le (abs_nonneg _)),← mul_add]
    apply mul_le_mul_of_nonneg_left _ hu.le
    have := Gamma_pos_of_pos hν.1
    rw [relative_eq _ _ _ hy,log_mul (by positivity) (ratio_strict hν ht x hy).ne',
      log_div (exp_pos _).ne' this.ne',log_exp]
    have hr := abs_le.mp (ratio_log hν ht x hy)
    have hg := abs_le.mp (le_refl |log (Gamma ν)|)
    have hp : 0 < y := hy
    unfold c
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2,hg.1,hg.2]
  obtain ⟨hi,hi'⟩ := normalized hν t x
  obtain ⟨hj,hj'⟩ := conditional_mean hν t x
  have hk : Integrable (fun y => U ν (t,x) y*y + U ν (t,x) y*c) ray :=
    hj.add (hi.mul_const _)
  have hm : Measurable (Layer.entropy ν (U ν (t,x))) :=
    (ent_meas ν).comp (measurable_const.prodMk measurable_id)
  refine ⟨hk.mono' hm.aestronglyMeasurable hh,?_⟩
  have he := norm_integral_le_of_norm_le hk hh
  unfold Wave.mean at hj'
  rw [Real.norm_eq_abs,integral_add hj (hi.mul_const _),hj',integral_mul_const,hi',one_mul] at he
  apply ((le_abs_self _).trans he).trans
  unfold c
  linarith [(M_range hν ht x).2]

theorem entropy_bound :
    Integrable (fun x => base (t,x)*entropy ν (t,x)) ∧
    (∫ x, base (t,x)*entropy ν (t,x)) ≤ 2*ν+2+|log (Gamma ν)|+4*1 := by
  have hm : Measurable (entropy ν) :=
    (ent_meas ν).stronglyMeasurable.integral_prod_right'.measurable
  refine weighted_integrable ht (F := fun x => entropy ν (t,x))
    (hm.comp (measurable_const.prodMk measurable_id)) zero_le_one (fun x => ?_)
    (fun x => (entropy_point hν ht x).2)
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy =>
    mul_nonneg (U_pos hν ht x hy).le (abs_nonneg _))

end Coupling

end
end LSV.Calibration.CIR
