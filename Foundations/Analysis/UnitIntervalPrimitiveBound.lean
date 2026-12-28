/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! Supremum estimates for Banach-valued one-dimensional interval primitives. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

open intervalIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The norm of a Banach-valued function represented by an interval
primitive is bounded by the integrated value and derivative norms on
any unit interval. -/
theorem norm_le_integral_of_unit_intervalPrimitive (f g : ℝ → X) (a x : ℝ)
    (hx : x ∈ Icc a (a+1)) (hInt : IntervalIntegrable g volume a (a+1))
    (hF : ∀ t ∈ Icc a (a+1), f t = f a+∫ s in a..t, g s)
    (hNorm : IntervalIntegrable (fun t => ‖f t‖) volume a (a+1)) :
    ‖f x‖ ≤ (∫ t in a..(a+1), ‖f t‖)+(∫ t in a..(a+1), ‖g t‖) := by
  have ha : a ≤ a+1 := by linarith
  have hVar {u v : ℝ} (hu : a ≤ u) (hv : v ≤ a+1) (huv : u ≤ v) :
      ‖f v-f u‖ ≤ ∫ t in a..(a+1), ‖g t‖ := by
    have hu' : u ∈ Icc a (a+1) := ⟨hu,huv.trans hv⟩
    have hv' : v ∈ Icc a (a+1) := ⟨hu.trans huv,hv⟩
    have hAu : IntervalIntegrable g volume a u := hInt.mono_set' (by
      rw [uIoc_of_le hu,uIoc_of_le ha]
      exact Ioc_subset_Ioc le_rfl hu'.2)
    have hB : IntervalIntegrable g volume u v := hInt.mono_set' (by
      rw [uIoc_of_le huv,uIoc_of_le ha]
      exact Ioc_subset_Ioc hu hv)
    have he := integral_add_adjacent_intervals hAu hB
    have e : f v-f u = ∫ t in u..v, g t := by
      rw [hF v hv',hF u hu',← he]
      abel
    rw [e]
    exact (intervalIntegral.norm_integral_le_integral_norm huv).trans
      (integral_mono_interval hu huv hv (ae_of_all _ fun _ => norm_nonneg _) hInt.norm)
  have h (y : ℝ) (hy : y ∈ Icc a (a+1)) : ‖f x‖ ≤ ‖f y‖+∫ t in a..(a+1), ‖g t‖ := by
    have hd : ‖f x-f y‖ ≤ ∫ t in a..(a+1), ‖g t‖ := by
      rcases le_total y x with hxy | hxy
      · exact hVar hy.1 hx.2 hxy
      · rw [norm_sub_rev]
        exact hVar hx.1 hy.2 hxy
    calc
      ‖f x‖ = ‖f y+(f x-f y)‖ := by congr 1; abel
      _ ≤ ‖f y‖+‖f x-f y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl hd
  let C := ∫ t in a..(a+1), ‖g t‖
  have he := integral_mono_on ha (intervalIntegrable_const (c := ‖f x‖))
    (hNorm.add (intervalIntegrable_const (c := C))) h
  rw [integral_add hNorm (intervalIntegrable_const (c := C)),intervalIntegral.integral_const,intervalIntegral.integral_const,
    show a+1-a = 1 by ring,one_smul,one_smul] at he
  exact he

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem integral_norm_on_unit_le_sqrt_integral_sq (f : ℝ → X) (a : ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioc a (a+1)))) :
    (∫ t in a..(a+1), ‖f t‖) ≤ Real.sqrt (∫ t in a..(a+1), ‖f t‖^2) := by
  let μ := volume.restrict (Ioc a (a+1))
  have ha : a ≤ a+1 := by linarith
  have hμ : μ univ = 1 := by
    change volume.restrict (Ioc a (a+1)) univ = 1
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,show a+1-a = 1 by ring,ENNReal.ofReal_one]
  have hF : MemLp (fun t => ‖f t‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using hf.norm
  have hG : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all μ fun _ => norm_nonneg _) (ae_of_all μ fun _ => zero_le_one) hF hG
  have hMass : (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 := by
    simp [MeasureTheory.integral_const,measureReal_def,hμ]
  simp only [mul_one,Real.rpow_two,one_pow,hMass,← Real.sqrt_eq_rpow,Real.sqrt_one] at h
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le ha]
  exact h

/-- The supremum norm of the unit-window primitive is controlled by its
Bochner square-integrable value and derivative on that window. -/
theorem norm_le_L2_of_unit_intervalPrimitive (f g : ℝ → X) (a x : ℝ)
    (hx : x ∈ Icc a (a+1)) (hF : ∀ t ∈ Icc a (a+1), f t = f a+∫ s in a..t, g s)
    (hf : MemLp f 2 (volume.restrict (Ioc a (a+1))))
    (hg : MemLp g 2 (volume.restrict (Ioc a (a+1)))) :
    ‖f x‖ ≤ Real.sqrt (∫ t in a..(a+1), ‖f t‖^2)+Real.sqrt (∫ t in a..(a+1), ‖g t‖^2) := by
  have ha : a ≤ a+1 := by linarith
  have hInt : IntervalIntegrable g volume a (a+1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 (hg.integrable (by norm_num))
  have hNorm : IntervalIntegrable (fun t => ‖f t‖) volume a (a+1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 ((hf.integrable (by norm_num)).norm)
  exact (norm_le_integral_of_unit_intervalPrimitive f g a x hx hInt hF hNorm).trans
    (add_le_add (integral_norm_on_unit_le_sqrt_integral_sq f a hf)
      (integral_norm_on_unit_le_sqrt_integral_sq g a hg))

end DufetelleMath.Analysis
