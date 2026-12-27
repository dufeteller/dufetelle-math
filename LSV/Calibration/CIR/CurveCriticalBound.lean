/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveCompensation

/-!
# Truncated reciprocal moments and the critical root bound

The reference curve carries the physical density and the scalar price law.
No approximation sequence is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR.Reference.Curve
noncomputable section

open LSV.Interval (Cylinder)
open Physical
open Sequence.Limit (step step_pos step_limit step_succ step_le radius radius_pos
  radius_le radius_power radius_succ massConstant half_retained gate gate_bounds
  gate_measurable gate_limit gain gain_nonneg cancel_sum)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {F : Reference D P μ} {L : F.Curve} {S : Strip D}
  {G : Cylinder → ℝ} {C : ℝ} {n : ℕ} {z : ℝ × ℝ}

def reciprocal (L : F.Curve) (z : ℝ × ℝ) (n : ℕ) :=
  (Ici (radius n)).indicator (fun y => L.conditional (z,y)/y)

theorem Fibre.reciprocal_bounds (h : L.Fibre z) (n : ℕ) (y : ℝ) :
    L.reciprocal z n y ∈ Icc 0 (L.conditional (z,y)/radius n) := by
  have hn := h.nonnegative y
  have hr := radius_pos n
  by_cases hy : y ∈ Ici (radius n)
  · rw [reciprocal,indicator_of_mem hy]
    exact ⟨div_nonneg hn (hr.le.trans hy),div_le_div_of_nonneg_left hn hr hy⟩
  rw [reciprocal,indicator_of_notMem hy]
  exact ⟨le_rfl,by positivity⟩

theorem Fibre.reciprocal_integrable (h : L.Fibre z) (n : ℕ) :
    Integrable (L.reciprocal z n) ray := by
  refine (h.density.div_const (radius n)).mono'
    (((h.density.aemeasurable.div measurable_id.aemeasurable).aestronglyMeasurable).indicator
      measurableSet_Ici) ?_
  exact ae_of_all _ fun y => (Real.norm_of_nonneg (h.reciprocal_bounds n y).1).trans_le
      (h.reciprocal_bounds n y).2

theorem Critical.reciprocal_total (h : L.Critical C z) (n : ℕ) :
    (∫ y, L.reciprocal z n y ∂ray) ≤ 8*C/step n := by
  have hf := h.toFibre
  induction n with
  | zero =>
    refine (integral_mono (hf.reciprocal_integrable 0) (h.density.div_const (radius 0))
      (fun y => (hf.reciprocal_bounds 0 y).2)).trans ?_
    rw [integral_div,h.mass]
    norm_num [radius,step]
    linarith [h.large]
  | succ n ih =>
    let f := (Iio (radius n)).indicator (fun y => L.conditional (z,y))
    have hi : Integrable f ray := h.density.indicator measurableSet_Iio
    have hr := radius_pos (n+1)
    have h₁ (y : ℝ) : L.reciprocal z (n+1) y ≤ L.reciprocal z n y + f y/radius (n+1) := by
      by_cases hy : y ∈ Iio (radius n)
      · rw [show f y = _ from indicator_of_mem hy (fun v => L.conditional (z,v))]
        exact (hf.reciprocal_bounds _ _).2.trans
          (le_add_of_nonneg_left (hf.reciprocal_bounds _ _).1)
      have hh : radius n ≤ y := le_of_not_gt hy
      have hh' : radius (n+1) ≤ y := by rw [radius_succ]; linarith [radius_pos n]
      rw [show f y = 0 from indicator_of_notMem hy _,reciprocal,indicator_of_mem (mem_Ici.mpr hh'),
        reciprocal,indicator_of_mem (mem_Ici.mpr hh),zero_div,add_zero]
    refine (integral_mono (hf.reciprocal_integrable _) ((hf.reciprocal_integrable n).add
      (hi.div_const (radius (n+1)))) h₁).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hf.reciprocal_integrable n) (hi.div_const _),integral_div]
    refine (add_le_add ih (div_le_div_of_nonneg_right (h.bound n) hr.le)).trans_eq ?_
    rw [radius_succ,step_succ,radius]
    have := step_pos n
    field_simp
    ring

def majorant (L : F.Curve) (z : ℝ × ℝ) (n : ℕ) (y : ℝ) :=
  (1+bonus P.ν)^2/(radius n * mean L.p z) * (L.conditional (z,y)+L.reciprocal z n y)

theorem Fibre.majorant_integrable (h : L.Fibre z) (n : ℕ) :
    Integrable (L.majorant z n) ray :=
  (h.density.add (h.reciprocal_integrable n)).const_mul _

theorem Fibre.majorant_nonneg (h : L.Fibre z) (n : ℕ) (y : ℝ) :
    0 ≤ L.majorant z n y := by
  have hp := mean_pos L.p z
  have hr := radius_pos n
  exact mul_nonneg (by positivity) (add_nonneg (h.nonnegative y) (h.reciprocal_bounds n y).1)

theorem Fibre.majorant_bound (h : L.Fibre z) (n : ℕ) :
    ∀ᵐ y ∂ray, (multiplier P (radius n) y * L.root .price (z,y))^2 ≤
      L.majorant z n y * gate n y := by
  filter_upwards [h.horizontal,ae_restrict_mem measurableSet_Ioi] with y he hy
  have hp : 0 < y := hy
  have hr := radius_pos n
  have hm := mean_pos L.p z
  rcases le_or_gt y (radius n) with hh|hh
  · simp only [multiplier,chi,hh,ite_true,zero_div,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact mul_nonneg (h.majorant_nonneg _ _) (gate_bounds n hp).1
  obtain ⟨hl,hu⟩ := chi_bounds P.positive (radius n) y
  rw [mul_pow,he,multiplier,div_pow,majorant,reciprocal,
    indicator_of_mem (mem_Ici.mpr hh.le),gate,ite_eq_left hh.le]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sq_nonneg y))
    (div_nonneg (mul_nonneg hp.le (h.nonnegative y)) hm.le)).trans_eq ?_
  field_simp
  ring

theorem Critical.majorant_total (h : L.Critical C z) (hn : 0 < n)
    (hs : massConstant P C * step n^2 ≤ 1/2) :
    (∫ y, L.majorant z n y ∂ray) ≤ gain P C n * L.cut (radius n) z^2 := by
  have hh := h.toFibre
  have hp := mean_pos L.p z
  have hd := step_pos n
  have hr := radius_pos n
  have hu : 1/2 ≤ 1-L.residual (radius n) z := by
    linarith [(le_abs_self _).trans ((h.residual_bound hn).trans hs)]
  rw [hh.cut_eq,div_pow,sq_sqrt (hh.retention _).2.1,sq_sqrt hp.le]
  unfold majorant
  rw [integral_const_mul,integral_add h.density (hh.reciprocal_integrable _),h.mass]
  have hi : 1+(∫ y, L.reciprocal z n y ∂ray) ≤ 9*C/step n := by
    have hc : 1 ≤ C/step n := (one_le_div hd).mpr ((step_le n).trans h.large)
    exact (add_le_add hc (h.reciprocal_total n)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ (1+bonus P.ν)^2/(radius n * mean L.p z))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu hp.le) (gain_nonneg P h.large n))
  unfold gain radius
  field_simp
  ring

end
end LSV.Calibration.CIR.Reference.Curve
