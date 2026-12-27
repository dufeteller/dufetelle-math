/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.OrderedIntegralRemainder

/-! Scalar-payoff invariance and the ordered Duhamel remainder bound. -/

open Set MeasureTheory intervalIntegral
open scoped Topology

namespace DufetelleMath.MathematicalFinance

/-- Given the two integral perturbation identities, the scalar payoff
error of the first variation is bounded by the ordered second integral. -/
theorem norm_pricePayoff_remainder_le_of_duhamel
    {T M a b : ℝ} (hT : 0 ≤ T) (A B : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hA : IntervalIntegrable A volume 0 T) (hB : IntervalIntegrable B volume 0 T)
    (hvalue : b-a = ∫ t in 0..T, B t)
    (hslice : ∀ t ∈ Icc 0 T, B t - A t = ∫ u in 0..t, F t u)
    (hbound : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 t, ‖F t u‖ ≤ M) :
    ‖b-a-(∫ t in 0..T, A t)‖ ≤ M*T^2/2 := by
  rw [hvalue, ← intervalIntegral.integral_sub hB hA]
  have he : (∫ t in 0..T, B t - A t) = ∫ t in 0..T, (∫ u in 0..t, F t u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    exact hslice
  rw [he]
  exact Analysis.norm_ordered_double_integral_le hT F hbound

/-- The ordered Duhamel estimate gives the Fréchet derivative when the
first integral is a bounded linear functional of the perturbation. -/
theorem hasFDerivAt_pricePayoff_of_duhamel
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (price : D → ℝ) (L : D →L[ℝ] ℝ) (x : D)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (h : ∀ᶠ e in 𝓝 (0 : D),
      ∃ (A B : ℝ → ℝ) (F : ℝ → ℝ → ℝ),
        IntervalIntegrable A volume 0 T ∧ IntervalIntegrable B volume 0 T ∧
        L e = (∫ t in 0..T, A t) ∧ price (x+e) - price x = (∫ t in 0..T, B t) ∧
        (∀ t ∈ Icc 0 T, B t - A t = ∫ u in 0..t, F t u) ∧
        ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 t, ‖F t u‖ ≤ C * ‖e‖^2) :
    HasFDerivAt price L x := by
  apply Analysis.hasFDerivAt_of_quadratic_remainder price L x (C := C*T^2/2) (by positivity)
  filter_upwards [h] with e he
  obtain ⟨A,B,F,hA,hB,hL,hprice,hF,hbound⟩ := he
  rw [hL]
  exact (norm_pricePayoff_remainder_le_of_duhamel hT A B F hA hB hprice hF hbound).trans_eq
    (by ring)

/-- A payoff of the price alone has equal value under any two laws
having the prescribed price marginal. -/
theorem integral_pricePayoff_eq_of_same_marginal
    {Ω₁ Ω₂ P : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace P]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {X : Ω₁ → P} {Y : Ω₂ → P}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν) (he : μ.map X = ν.map Y)
    (payoff : P → ℝ) (hp : AEStronglyMeasurable payoff (μ.map X)) :
    (∫ x, payoff (X x) ∂μ) = ∫ y, payoff (Y y) ∂ν := by
  rw [← integral_map hX hp, he, integral_map hY (he ▸ hp)]

/-- Changing parameters locally while keeping the prescribed scalar
marginal fixed gives a zero derivative for a price-only payoff. -/
theorem hasFDerivAt_pricePayoff_eq_zero_of_fixed_marginal
    {D Ω P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasurableSpace Ω] [MeasurableSpace P]
    (μ : D → Measure Ω) (X : Ω → P) (d : D)
    (hX : Measurable X) (payoff : P → ℝ) (hp : AEStronglyMeasurable payoff ((μ d).map X))
    (he : ∀ᶠ e in 𝓝 d, (μ e).map X = (μ d).map X) :
    HasFDerivAt (fun e => ∫ x, payoff (X x) ∂μ e) (0 : D →L[ℝ] ℝ) d := by
  have hh : (fun _ : D => ∫ x, payoff (X x) ∂μ d) =ᶠ[𝓝 d]
      fun e => ∫ x, payoff (X x) ∂μ e := he.mono fun e he' =>
    integral_pricePayoff_eq_of_same_marginal hX.aemeasurable hX.aemeasurable he'.symm payoff hp
  exact (hasFDerivAt_const (𝕜 := ℝ) (∫ x, payoff (X x) ∂μ d) d).congr_of_eventuallyEq hh.symm

end DufetelleMath.MathematicalFinance
