/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stability of the two conditional laws and their geometric mean

The displacement of the logarithm of each normalizer is bounded by the
supremum of the displacement of the exponent. Unit mass is sufficient.
Testing any of the three flux densities against a bounded observable
therefore gives a global Lipschitz estimate. The normalization constants
need no separate positive lower bound.
-/

open MeasureTheory Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Unit-mass density with respect to the same reference on the fibre. -/
structure UnitDensity (ν : Measure α) (u : α → ℝ) : Prop where
  integrable : Integrable u ν
  positive : ∀ᵐ y ∂ν, 0 < u y
  mass : (∫ y, u y ∂ν) = 1

variable {u v u' v' : α → ℝ} {D : ℝ}

private theorem normalizer_upper (hu : UnitDensity ν u) (hv : UnitDensity ν v)
    {c : ℝ} (h : ∀ᵐ y ∂ν, c - D ≤ log (u y) - log (v y)) :
    c ≤ D := by
  have hle : (fun y => exp (c-D) * v y) ≤ᵐ[ν] u := by
    filter_upwards [hu.positive,hv.positive,h] with y hy hy' hs
    have hh := exp_le_exp.mpr hs
    rw [exp_sub (log (u y)), exp_log hy,exp_log hy'] at hh
    exact (le_div_iff₀ hy').mp hh
  have hh := integral_mono_ae (hv.integrable.const_mul _) hu.integrable hle
  rw [integral_const_mul,hu.mass,hv.mass,mul_one,exp_le_one_iff] at hh
  exact sub_nonpos.mp hh

theorem UnitDensity.log_displacement (hu : UnitDensity ν u) (hv : UnitDensity ν v)
    (c : ℝ) (h : ∀ᵐ y ∂ν, |log (u y) - log (v y) - c| ≤ D) :
    ∀ᵐ y ∂ν, |log (u y) - log (v y)| ≤ 2*D := by
  have h₁ := normalizer_upper (c := c) (D := D) hu hv
    (h.mono fun y hy => by linarith [(abs_le.mp hy).1])
  have h₂ := normalizer_upper (c := -c) (D := D) hv hu
    (h.mono fun y hy => by linarith [(abs_le.mp hy).2])
  filter_upwards [h] with y hy
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩

private theorem sub_le_log_error {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hle : log a - log b ≤ D) : a - b ≤ a * D := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul (b/a),div_mul_cancel₀ _ ha.ne',one_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hle ha.le]

theorem abs_sub_le_log_error {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |log a - log b| ≤ D) : |a - b| ≤ D * (a + b) := by
  have hD := (abs_nonneg _).trans h
  have h₁ := sub_le_log_error ha hb (abs_le.mp h).2
  have h₂ := sub_le_log_error (D := D) hb ha (by linarith [(abs_le.mp h).1])
  exact abs_le.mpr ⟨by linarith [mul_nonneg ha.le hD],by linarith [mul_nonneg hb.le hD]⟩

def geometric (u v : α → ℝ) (y : α) := sqrt (u y * v y)

structure SubDensity (ν : Measure α) (u : α → ℝ) : Prop where
  integrable : Integrable u ν
  positive : ∀ᵐ y ∂ν, 0 < u y
  mass : (∫ y, u y ∂ν) ≤ 1

theorem UnitDensity.subdensity (hu : UnitDensity ν u) : SubDensity ν u :=
  ⟨hu.integrable,hu.positive,hu.mass.le⟩

theorem UnitDensity.geometric_subdensity (hu : UnitDensity ν u) (hv : UnitDensity ν v) :
    SubDensity ν (geometric u v) := by
  have hpos : ∀ᵐ y ∂ν, 0 < geometric u v y :=
    (hu.positive.and hv.positive).mono fun _ hy => Real.sqrt_pos.2 (mul_pos hy.1 hy.2)
  have hle : ∀ᵐ y ∂ν, geometric u v y ≤ (u y + v y) / 2 := by
    filter_upwards [hu.positive,hv.positive] with y ha hb
    unfold geometric
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg (u y - v y)]⟩
  have hi := (hu.integrable.add hv.integrable).div_const (2:ℝ)
  have hm : AEStronglyMeasurable (geometric u v) ν :=
    continuous_sqrt.comp_aestronglyMeasurable
      (hu.integrable.aestronglyMeasurable.mul hv.integrable.aestronglyMeasurable)
  have hg : Integrable (geometric u v) ν := hi.mono' hm
    ((hpos.and hle).mono fun _ hy => (Real.norm_of_nonneg hy.1.le).le.trans hy.2)
  refine ⟨hg,hpos,(integral_mono_ae hg hi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div,integral_add hu.integrable hv.integrable,hu.mass,hv.mass]
  norm_num

theorem geometric_log_displacement (hu : UnitDensity ν u) (hv : UnitDensity ν v)
    (hu' : UnitDensity ν u') (hv' : UnitDensity ν v')
    (h : ∀ᵐ y ∂ν, |log (u y) - log (u' y)| ≤ D)
    (h' : ∀ᵐ y ∂ν, |log (v y) - log (v' y)| ≤ D) :
    ∀ᵐ y ∂ν, |log (geometric u v y) - log (geometric u' v' y)| ≤ D := by
  filter_upwards [hu.positive,hv.positive,hu'.positive,hv'.positive,h,h']
    with y a b a' b' h₁ h₂
  rw [geometric,geometric,log_sqrt (mul_pos a b).le,log_sqrt (mul_pos a' b').le,
    log_mul a.ne' b.ne',log_mul a'.ne' b'.ne']
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

theorem SubDensity.test_bound (hu : SubDensity ν u) {k : α → ℝ} (hk : Measurable k)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ y ∂ν, ‖k y‖ ≤ B) :
    Integrable (fun y => k y * u y) ν ∧ ‖∫ y, k y * u y ∂ν‖ ≤ B := by
  have hi := hu.integrable.bdd_mul hk.aestronglyMeasurable hb
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  have hh : ∀ᵐ y ∂ν, ‖k y * u y‖ ≤ B * u y := by
    filter_upwards [hu.positive,hb] with y hy h
    rw [norm_mul,Real.norm_of_nonneg hy.le]
    exact mul_le_mul_of_nonneg_right h hy.le
  refine (integral_mono_ae hi.norm (hu.integrable.const_mul B) hh).trans ?_
  rw [integral_const_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.mass hB

theorem SubDensity.test_difference (hu : SubDensity ν u) (hv : SubDensity ν v)
    (hD : 0 ≤ D) (h : ∀ᵐ y ∂ν, |log (u y) - log (v y)| ≤ D)
    {k : α → ℝ} (hk : Measurable k) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ y ∂ν, ‖k y‖ ≤ B) :
    ‖(∫ y, k y * u y ∂ν) - (∫ y, k y * v y ∂ν)‖ ≤ 2*B*D := by
  have hi := (hu.test_bound hk hB hb).1
  have hj := (hv.test_bound hk hB hb).1
  rw [← integral_sub hi hj]
  apply (norm_integral_le_integral_norm _).trans
  have hh : ∀ᵐ y ∂ν, ‖k y * u y - k y * v y‖ ≤ (B*D) * (u y + v y) := by
    filter_upwards [hu.positive,hv.positive,h,hb] with y a b hy hky
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (u y - v y),mul_assoc]
    exact mul_le_mul hky (abs_sub_le_log_error a b hy) (abs_nonneg _) hB
  refine (integral_mono_ae (hi.sub hj).norm
    ((hu.integrable.add hv.integrable).const_mul (B*D)) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hu.integrable hv.integrable]
  have hsum := add_le_add hu.mass hv.mass
  linarith [mul_le_mul_of_nonneg_left hsum (mul_nonneg hB hD)]

end
end LSV.Interval
