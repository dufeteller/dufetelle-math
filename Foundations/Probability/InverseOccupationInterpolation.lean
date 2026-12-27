/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Interpolate a finite inverse-factor occupation moment at the edge
of the positive factor's singularity. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- The time Hölder interpolation between the first and higher
inverse-factor integrals. -/
theorem lintegral_rpow_le_interpolate_of_nonneg
    {T : Type*} [MeasurableSpace T] (μ : Measure T) (f : T → ℝ≥0∞)
    (hf : Measurable f) {p l : ℝ} (hp : 0 ≤ p) (h₀ : 0 < l) (h₁ : l < 1) :
    (∫⁻ t, (f t)^(1+l*(p-1)) ∂μ) ≤
      (∫⁻ t, f t ∂μ)^(1-l)*(∫⁻ t, (f t)^p ∂μ)^l := by
  let a := fun t => (f t)^(1-l)
  let b := fun t => ((f t)^p)^l
  have ha : Measurable a := hf.pow_const _
  have hb : Measurable b := (hf.pow_const _).pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.one_sub_inv_inv h₀ h₁)
    ha.aemeasurable hb.aemeasurable
  have hAB (t : T) : (a*b) t = (f t)^(1+l*(p-1)) := by
    dsimp only [Pi.mul_apply,a,b]
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (mul_nonneg hp h₀.le)]
    congr 1
    ring
  have hA (t : T) : (a t)^((1-l)⁻¹) = f t := by
    dsimp only [a]
    rw [← ENNReal.rpow_mul,mul_inv_cancel₀ (sub_ne_zero.mpr h₁.ne'),ENNReal.rpow_one]
  have hB (t : T) : (b t)^(l⁻¹) = (f t)^p := by
    dsimp only [b]
    rw [← ENNReal.rpow_mul (f t^p),mul_inv_cancel₀ h₀.ne',ENNReal.rpow_one]
  simp_rw [hAB,hA,hB,one_div,inv_inv] at h
  exact h

/-- Small nonnegative powers are bounded by one plus the variable,
so any such power of a first-moment variable is integrable. -/
theorem ennreal_rpow_le_one_add {x : ℝ≥0∞} {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    x^r ≤ 1+x := by
  rcases le_total x 1 with h | h
  · have hh := ENNReal.rpow_le_rpow_of_exponent_ge h h₀
    rw [ENNReal.rpow_zero] at hh
    exact hh.trans le_self_add
  · have hh := ENNReal.rpow_le_rpow_of_exponent_le h h₁
    rw [ENNReal.rpow_one] at hh
    exact hh.trans le_add_self

/-- The probability-side interpolation combines a high moment of the
low inverse occupation integral with a first moment of the higher one.
The condition (2lNleq 1) limits the power of the latter. -/
theorem lintegral_inverseOccupation_interpolation_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B C : Ω → ℝ≥0∞) (hB : Measurable B) (hC : Measurable C)
    {l N : ℝ} (hl₀ : 0 < l) (hN : 0 ≤ N) (hSmall : 2*l*N ≤ 1)
    (hPoint : ∀ ω, A ω ≤ (B ω)^(1-l)*(C ω)^l)
    (hBL : (∫⁻ ω, (B ω)^(2*(1-l)*N) ∂μ) < ∞)
    (hCL : (∫⁻ ω, C ω ∂μ) < ∞) :
    (∫⁻ ω, (A ω)^N ∂μ) < ∞ := by
  let f := fun ω => (B ω)^((1-l)*N)
  let g := fun ω => (C ω)^(l*N)
  have hf : Measurable f := hB.pow_const _
  have hg : Measurable g := hC.pow_const _
  have hBound (ω : Ω) : (A ω)^N ≤ (f*g) ω := by
    refine (ENNReal.rpow_le_rpow (hPoint ω) hN).trans_eq ?_
    dsimp only [Pi.mul_apply,f,g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hN,← ENNReal.rpow_mul,← ENNReal.rpow_mul]
  have hHolder : Real.HolderConjugate 2 2 := ⟨by norm_num,by norm_num,by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hHolder hf.aemeasurable hg.aemeasurable
  have hF (ω : Ω) : (f ω)^(2:ℝ) = (B ω)^(2*(1-l)*N) := by
    dsimp only [f]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hG (ω : Ω) : (g ω)^(2:ℝ) = (C ω)^(2*l*N) := by
    dsimp only [g]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp_rw [hF,hG] at hh
  have hCV : (∫⁻ ω, (C ω)^(2*l*N) ∂μ) < ∞ := by
    refine (lintegral_mono (fun ω => ennreal_rpow_le_one_add
      (show 0 ≤ 2*l*N by positivity) hSmall)).trans_lt ?_
    rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,hCL⟩
  refine ((lintegral_mono hBound).trans hh).trans_lt ?_
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBL.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCV.ne)

/-- Any prescribed finite moment of an inverse occupation integral is
available at a power strictly above one, from all moments at power one
and a first moment at a single larger power. -/
theorem exists_inverseOccupation_power_with_moment
    {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (τ : Measure T) [IsFiniteMeasure μ] [SFinite τ]
    (f : Ω → T → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    {p N : ℝ} (hp : 1 < p) (hN : 0 ≤ N)
    (hLow : ∀ q : ℝ, 0 ≤ q → (∫⁻ ω, (∫⁻ t, f ω t ∂τ)^q ∂μ) < ∞)
    (hHigh : (∫⁻ ω, ∫⁻ t, (f ω t)^p ∂τ ∂μ) < ∞) :
    ∃ a : ℝ, 1 < a ∧ a < p ∧ (∫⁻ ω, (∫⁻ t, (f ω t)^a ∂τ)^N ∂μ) < ∞ := by
  let l := (2*(N+1))⁻¹
  have hDen : 0 < 2*(N+1) := by positivity
  have hl₀ : 0 < l := inv_pos.mpr hDen
  have hl₁ : l < 1 := by
    dsimp only [l]
    rw [← one_div,div_lt_iff₀ hDen]
    linarith only [hN]
  let a := 1+l*(p-1)
  have ha₀ : 1 < a := by
    dsimp only [a]
    linarith only [mul_pos hl₀ (sub_pos.mpr hp)]
  have ha₁ : a < p := by
    dsimp only [a]
    nlinarith only [mul_lt_mul_of_pos_right hl₁ (sub_pos.mpr hp)]
  have hSmall : 2*l*N ≤ 1 := by
    have he : 2*l*N = N/(N+1) := by
      dsimp only [l]
      field_simp [hDen.ne',show N+1 ≠ 0 from (by positivity : 0 < N+1).ne']
    rw [he,div_le_one (by positivity)]
    linarith only [hN]
  let A := fun ω => ∫⁻ t, (f ω t)^a ∂τ
  let B := fun ω => ∫⁻ t, f ω t ∂τ
  let C := fun ω => ∫⁻ t, (f ω t)^p ∂τ
  have hB : Measurable B := hf.lintegral_prod_right
  have hC : Measurable C := (hf.pow_const p).lintegral_prod_right'
  refine ⟨a,ha₀,ha₁,lintegral_inverseOccupation_interpolation_lt_top μ A B C hB hC hl₀ hN hSmall ?_ ?_ hHigh⟩
  · intro ω
    have hMeas : Measurable (f ω) := hf.comp (measurable_const.prodMk measurable_id)
    exact lintegral_rpow_le_interpolate_of_nonneg τ (f ω) hMeas ((zero_le_one : (0:ℝ) ≤ 1).trans hp.le) hl₀ hl₁
  · exact hLow (2*(1-l)*N) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hl₁.le)) hN)

/-- After choosing the finite occupation budget (a), a nonempty interval
of singularity exponents above one admits a finite reflexive time pivot. -/
theorem exists_reflexive_pivot_exponent_above_critical
    {a p₀ ν : ℝ} (ha : 1 < a) (hp₀ : 0 < p₀) (hν : p₀ < ν) :
    ∃ δ > 0, ∀ ω ∈ Set.Ico 1 (1+δ),
      ω < a ∧ ω*p₀ < ν ∧
        ∃ σ > 1, σ*ω < a ∧ 2 < 2*σ/(σ-1) := by
  have hν' : 1 < ν/p₀ := (lt_div_iff₀ hp₀).2 (by simpa only [one_mul] using hν)
  let δ := min (a-1) (ν/p₀-1)/2
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hν')) (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro ω hω
  have hUpper := hω.2
  have h₁ : ω < a := by
    have hh := min_le_left (a-1) (ν/p₀-1)
    dsimp only [δ] at hUpper
    linarith only [hh,hUpper,ha]
  have h₂ : ω*p₀ < ν := (lt_div_iff₀ hp₀).mp (by
    have hh := min_le_right (a-1) (ν/p₀-1)
    dsimp only [δ] at hUpper
    linarith only [hh,hUpper,hν'])
  have hω₀ : 0 < ω := zero_lt_one.trans_le hω.1
  have h₃ : 1 < a/ω := (lt_div_iff₀ hω₀).2 (by simpa only [one_mul] using h₁)
  let σ := (1+a/ω)/2
  have hσ : 1 < σ := by dsimp only [σ]; linarith only [h₃]
  refine ⟨h₁,h₂,σ,hσ,(lt_div_iff₀ hω₀).mp ?_,(lt_div_iff₀ (sub_pos.mpr hσ)).2 ?_⟩
  · dsimp only [σ]; linarith only [h₃]
  · linarith

end DufetelleMath.Probability
