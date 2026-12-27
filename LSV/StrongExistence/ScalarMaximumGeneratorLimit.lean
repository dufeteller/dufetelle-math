/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import LSV.StrongExistence.ScalarMaximumApproximation
import LSV.StrongExistence.ScalarMaximumCurvature

/-! Limit of the generators of the smooth maximum tests for a scalar
pair with a common driver. No continuity of the drift is needed. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

/-- This bound uses a common diffusion coefficient and needs no bound
on the initial positions or on their distance. -/
theorem scalar_maximum_curvature_le (ε x y σ τ L : ℝ) (hε : 0 < ε)
    (hL : |σ-τ| ≤ L*|x-y|) :
    0 ≤ deriv (deriv (smoothAbsolute ε)) (x-y)*(σ-τ)^2 ∧
      deriv (deriv (smoothAbsolute ε)) (x-y)*(σ-τ)^2 ≤ L^2*ε := by
  let r := Real.sqrt ((x-y)^2+ε^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrr : r^2 = (x-y)^2+ε^2 := Real.sq_sqrt (by positivity)
  have he : ε ≤ r := (Real.le_sqrt hε.le (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg _))
  have hA := pow_le_pow_left₀ (abs_nonneg _) hL 2
  rw [sq_abs,mul_pow,sq_abs] at hA
  rw [smoothAbsolute_curvature _ _ hε]
  change 0 ≤ ε^2/r^3*(σ-τ)^2 ∧ ε^2/r^3*(σ-τ)^2 ≤ L^2*ε
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_⟩
  have hb : (x-y)^2 ≤ r^2 := by rw [hrr]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hfrac : ε^2/r^3*(x-y)^2 ≤ ε := by
    calc
      _ ≤ ε^2/r^3*r^2 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ε^2/r := by field_simp
      _ ≤ ε := (div_le_iff₀ hr).2 (by nlinarith only [mul_le_mul_of_nonneg_left he hε.le])
  nlinarith only [mul_le_mul_of_nonneg_left hfrac (sq_nonneg L)]

/-- Under the same Lipschitz bound, the full smoothed-test generator
converges on any finite occupation measure. On the diagonal, the two
drift values agree because they are evaluations of the same coefficient. -/
theorem scalar_maximum_generator_integral_tendsto
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (X Y σ τ b c : E → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hσ : Measurable σ) (hτ : Measurable τ)
    (hb : Measurable b) (hc : Measurable c)
    {A B L : ℝ}
    (hbound : ∀ᵐ w ∂ν, |σ w| ≤ A ∧ |τ w| ≤ A ∧ |b w| ≤ B ∧ |c w| ≤ B ∧
      |σ w-τ w| ≤ L*|X w-Y w| ∧ (X w=Y w → b w=c w) ∧ (X w=Y w → σ w=τ w))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (he₁ : ∀ n, ε n ≤ 1) (hε₀ : Tendsto ε atTop (𝓝 0)) :
    let M := fun n w => smoothScalarMaximum (ε n) (X w) (Y w)
    let W := fun n w => smoothScalarMaximumWeight (ε n) (X w) (Y w)
    let blend := fun n (u v : E → ℝ) w => W n w*u w+(1-W n w)*v w
    let m := fun w => max (X w) (Y w)
    let pick := fun (u v : E → ℝ) w => if Y w ≤ X w then u w else v w
    Tendsto (fun n => ∫ w,
      deriv φ (M n w) * (blend n b c w +
        deriv (deriv (smoothAbsolute (ε n))) (X w-Y w)*(σ w-τ w)^2/4) +
      deriv (deriv φ) (M n w)*(blend n σ τ w)^2/2 ∂ν) atTop
      (𝓝 (∫ w, deriv φ (m w)*pick b c w +
        deriv (deriv φ) (m w)*(pick σ τ w)^2/2 ∂ν)) := by
  intro M W blend m pick
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hk.deriv
  obtain ⟨D,hD⟩ := hdd.continuous.bounded_above_of_compact_support hk.deriv.deriv
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let K := fun n w => deriv (deriv (smoothAbsolute (ε n))) (X w-Y w)*(σ w-τ w)^2
  have hK (n : ℕ) {w : E} (hL : |σ w-τ w| ≤ L*|X w-Y w|) :
      0 ≤ K n w ∧ K n w ≤ L^2*ε n :=
    scalar_maximum_curvature_le (ε n) (X w) (Y w) (σ w) (τ w) L (hε n) hL
  have hblend (n : ℕ) (u v : E → ℝ) (w : E) {S : ℝ}
      (hu : |u w| ≤ S) (hv : |v w| ≤ S) : |blend n u v w| ≤ S := by
    obtain ⟨hw₀,hw₁⟩ := smoothScalarMaximumWeight_mem_Icc (ε n) (X w) (Y w) (hε n)
    change 0 ≤ W n w at hw₀
    change W n w ≤ 1 at hw₁
    dsimp only [blend]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hw₀,abs_of_nonneg (sub_nonneg.mpr hw₁)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hw₀)
      (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw₁))).trans_eq (by ring)
  apply tendsto_integral_of_dominated_convergence (fun _ => C*(B+L^2/4)+D*A^2/2)
  · intro n
    have hM : Measurable (M n) := by
      unfold M smoothScalarMaximum
      exact ((hX.add hY).add ((smoothAbsolute_contDiff (ε n) (hε n)).continuous.measurable.comp
        (hX.sub hY))).div_const 2
    have hW : Measurable (W n) := by
      have hWeight : W n = fun w => (1+(X w-Y w)/Real.sqrt ((X w-Y w)^2+(ε n)^2))/2 := by
        funext w
        simp only [W,smoothScalarMaximumWeight,(smoothAbsolute_hasDerivAt _ _ (hε n)).deriv]
      rw [hWeight]
      fun_prop
    have hG (u v : E → ℝ) (hu : Measurable u) (hv : Measurable v) : Measurable (blend n u v) :=
      (hW.mul hu).add ((measurable_const.sub hW).mul hv)
    have hKm : Measurable (K n) := by
      simp only [K,smoothAbsolute_curvature _ _ (hε n)]
      fun_prop
    exact (((hd.continuous.measurable.comp hM).mul ((hG b c hb hc).add (hKm.div_const 4))).add
      (((hdd.continuous.measurable.comp hM).mul ((hG σ τ hσ hτ).pow_const 2)).div_const 2)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hbound] with w hw
    obtain ⟨hs,ht,hb',hc',hl,_,_⟩ := hw
    have hvar : (blend n σ τ w)^2 ≤ A^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hblend n σ τ w hs ht) 2
    have hcurv : K n w ≤ L^2 := (hK n hl).2.trans (by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (he₁ n) (sq_nonneg L)))
    have hg : |blend n b c w+K n w/4| ≤ B+L^2/4 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_of_nonneg (div_nonneg (hK n hl).1 (by norm_num))]
      exact add_le_add (hblend n b c w hb' hc') (div_le_div_of_nonneg_right hcurv (by norm_num))
    change ‖deriv φ (M n w)*(blend n b c w+K n w/4) +
      deriv (deriv φ) (M n w)*(blend n σ τ w)^2/2‖ ≤ _
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg (blend n σ τ w))]
    norm_num
    have h₁ := mul_le_mul (hC (M n w)) (show ‖blend n b c w+K n w/4‖ ≤ _ from hg)
      (norm_nonneg _) hC₀
    have h₂ := mul_le_mul (hD (M n w)) hvar (sq_nonneg _) hD₀
    simp only [Real.norm_eq_abs] at h₁ h₂
    exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by norm_num))
  · filter_upwards [hbound] with w hw
    obtain ⟨_,_,_,_,hl,hbc,hστ⟩ := hw
    have hm := smoothScalarMaximum_tendsto (X w) (Y w) ε hε₀
    have hb' := smoothScalarMaximumWeight_blend_tendsto (X w) (Y w) (b w) (c w) hbc ε hε hε₀
    have hσ' := smoothScalarMaximumWeight_blend_tendsto (X w) (Y w) (σ w) (τ w) hστ ε hε hε₀
    have hK₀ : Tendsto (fun n => K n w) atTop (𝓝 0) := squeeze_zero
      (fun n => (hK n hl).1) (fun n => (hK n hl).2)
      (by simpa only [mul_zero] using hε₀.const_mul (L^2))
    have h₁ := (hd.continuous.continuousAt.tendsto.comp hm).mul (hb'.add (hK₀.div_const 4))
    have h₂ := ((hdd.continuous.continuousAt.tendsto.comp hm).mul (hσ'.pow 2)).div_const 2
    simpa only [Function.comp_def,zero_div,add_zero] using h₁.add h₂

end LSV
