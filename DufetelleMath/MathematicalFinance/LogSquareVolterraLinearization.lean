/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraBand

/-! Exact quadratic remainder of the log-square Volterra rate. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Rationalized remainder after linearizing the positive square root.
The denominator retains both leverage values. -/
theorem sqrt_sub_linear_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt y - Real.sqrt x - (y-x)/(2*Real.sqrt x) =
      -(y-x)^2 / (2*Real.sqrt x * (Real.sqrt y + Real.sqrt x)^2) := by
  have hx₂ := Real.sq_sqrt hx.le
  have hy₂ := Real.sq_sqrt hy.le
  have hx₀ := Real.sqrt_pos.mpr hx
  have hy₀ := Real.sqrt_pos.mpr hy
  generalize Real.sqrt x = X at *
  generalize Real.sqrt y = Y at *
  rw [← hx₂, ← hy₂]
  field_simp [hx₀.ne', (add_pos hy₀ hx₀).ne']
  ring

/-- On a leverage band the pointwise square-root remainder has the
uniform coefficient `1 / (8 * l * √l)`. -/
theorem abs_sqrt_sub_linear_le {l x y : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    |Real.sqrt y - Real.sqrt x - (y-x)/(2*Real.sqrt x)| ≤
      (y-x)^2 / (8*l*Real.sqrt l) := by
  have hx₀ := Real.sqrt_pos.mpr (hl.trans_le hx)
  have hy₀ := Real.sqrt_pos.mpr (hl.trans_le hy)
  have hl₀ := Real.sqrt_pos.mpr hl
  have hD₁ : 2*Real.sqrt l ≤ Real.sqrt y + Real.sqrt x := by
    linarith only [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy]
  have hD₂ : (2*Real.sqrt l)^2 ≤ (Real.sqrt y + Real.sqrt x)^2 :=
    pow_le_pow_left₀ (by positivity) hD₁ _
  have hD : 8*l*Real.sqrt l ≤ 2*Real.sqrt x * (Real.sqrt y + Real.sqrt x)^2 := by
    calc
      _ = 2*Real.sqrt l * (2*Real.sqrt l)^2 := by
        rw [mul_pow, Real.sq_sqrt hl.le]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) zero_le_two)
        hD₂ (sq_nonneg _) (by positivity)
  rw [sqrt_sub_linear_eq (hl.trans_le hx) (hl.trans_le hy), abs_div, abs_neg,
    abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hD

namespace LogSquareVolterraData

variable (d : LogSquareVolterraData)

/-- The time kernel of the formal first variation on the positive band. -/
noncomputable def linearKernel (b : ℝ → ℝ) (s t : ℝ) : ℝ :=
  d.drift (s,t) + d.leverage (s,t) / (2*Real.sqrt (b s))

/-- Multiplication by the rate factor and the ordered kernel contribution
in the Jacobian of the market equation. -/
noncomputable def linearMarketRate (b h : ℝ → ℝ) (t : ℝ) : ℝ :=
  d.rateFactor b t * h t + b t * (∫ s in 0..t, d.linearKernel b s t * h s)

/-- The first-variation kernel is positive and has the exact Lipschitz
constant used in the Picard and resolvent estimates. -/
theorem linearKernel_mem {b : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d.T) (hb : d.bLower ≤ b s) :
    d.linearKernel b s t ∈ Icc 0 d.kernelLipschitz := by
  have hB := d.drift_mem s t hs hst ht
  have hC := d.leverage_mem s t hs hst ht
  change _ ≤ _ ∧ _ ≤ _
  exact ⟨add_nonneg hB.1 (div_nonneg hC.1 (by positivity)),
    add_le_add hB.2 (div_le_div₀ d.leverageUpper_nonneg hC.2
      (by have := Real.sqrt_pos.mpr d.bLower_pos; positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) zero_le_two))⟩

/-- The factor remainder constant after multiplying the square-root
remainder by the leverage kernel. -/
noncomputable def factorRemainderBound : ℝ :=
  d.leverageUpper / (8 * d.bLower * Real.sqrt d.bLower)

theorem factorRemainderBound_nonneg : 0 ≤ d.factorRemainderBound :=
  div_nonneg d.leverageUpper_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) d.bLower_pos.le) (Real.sqrt_nonneg _))

private theorem intervalIntegrable_linear_direction {b h : ℝ → ℝ} (hb : Measurable b)
    (hh : Measurable h) (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    {M : ℝ} (hM : ∀ s ∈ Icc 0 d.T, |h s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    IntervalIntegrable (fun s => d.linearKernel b s t * h s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hB := d.measurable_drift.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hC := d.measurable_leverage.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hsqrt := Real.continuous_sqrt.measurable.comp hb
  have hm : Measurable (fun s => d.linearKernel b s t * h s) :=
    (hB.add (hC.div (measurable_const.mul hsqrt))).mul hh
  refine Integrable.of_bound hm.aestronglyMeasurable (d.kernelLipschitz * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Icc 0 d.T := ⟨hs.1.le, hs.2.trans ht.2⟩
  have hK := d.linearKernel_mem hs.1.le hs.2 ht.2 (hbBand s hs').1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK.1]
  exact mul_le_mul hK.2 (hM s hs') (abs_nonneg _) d.kernelLipschitz_nonneg

/-- Pointwise quadratic remainder of the kernel contribution. -/
theorem abs_kernel_sub_linear_le
    {s t x y M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d.T)
    (hx : d.bLower ≤ x) (hy : d.bLower ≤ y) (hM : |y-x| ≤ M) :
    |(d.drift (s,t) * y + d.leverage (s,t) * Real.sqrt y) -
      (d.drift (s,t) * x + d.leverage (s,t) * Real.sqrt x) -
      (d.drift (s,t) + d.leverage (s,t) / (2*Real.sqrt x)) * (y-x)| ≤
        d.factorRemainderBound * M^2 := by
  have hC := d.leverage_mem s t hs hst ht
  have hSq : (y-x)^2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hM 2
  have he :
      (d.drift (s,t) * y + d.leverage (s,t) * Real.sqrt y) -
      (d.drift (s,t) * x + d.leverage (s,t) * Real.sqrt x) -
      (d.drift (s,t) + d.leverage (s,t) / (2*Real.sqrt x)) * (y-x) =
        d.leverage (s,t) * (Real.sqrt y - Real.sqrt x - (y-x)/(2*Real.sqrt x)) := by ring
  rw [he, abs_mul, abs_of_nonneg hC.1]
  calc
    _ ≤ d.leverageUpper * ((y-x)^2 / (8*d.bLower*Real.sqrt d.bLower)) := mul_le_mul hC.2 (abs_sqrt_sub_linear_le d.bLower_pos hx hy)
      (abs_nonneg _) d.leverageUpper_nonneg
    _ ≤ d.leverageUpper * (M^2 / (8*d.bLower*Real.sqrt d.bLower)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSq (by
        have := d.bLower_pos
        positivity)) d.leverageUpper_nonneg
    _ = _ := by unfold factorRemainderBound; ring

/-- The Volterra rate factor has a uniform quadratic remainder after
the time integral of its first variation. -/
theorem abs_rateFactor_linear_remainder_le {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 d.T, |c t-b t| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    |d.rateFactor c t - d.rateFactor b t -
      (∫ s in 0..t, d.linearKernel b s t * (c s-b s))| ≤ t * (d.factorRemainderBound * M^2) := by
  let K := fun (f : ℝ → ℝ) s => d.drift (s,t) * f s + d.leverage (s,t) * Real.sqrt (f s)
  let L := fun s => d.linearKernel b s t * (c s-b s)
  let E := fun s => K c s-K b s-L s
  have hIb : IntervalIntegrable (K b) volume 0 t :=
    d.intervalIntegrable_kernel hb (fun s hs => ⟨d.bLower_pos.le.trans (hbBand s hs).1,(hbBand s hs).2⟩) ht
  have hIc : IntervalIntegrable (K c) volume 0 t :=
    d.intervalIntegrable_kernel hc (fun s hs => ⟨d.bLower_pos.le.trans (hcBand s hs).1,(hcBand s hs).2⟩) ht
  have hL : IntervalIntegrable L volume 0 t := d.intervalIntegrable_linear_direction hb (hc.sub hb) hbBand hM ht
  have hE : IntervalIntegrable E volume 0 t := (hIc.sub hIb).sub hL
  change |(d.m t + ∫ s in 0..t, K c s) - (d.m t + ∫ s in 0..t, K b s) - (∫ s in 0..t, L s)| ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hIc hIb,
    ← intervalIntegral.integral_sub (hIc.sub hIb) hL]
  calc
    _ ≤ ∫ s in 0..t, |E s| := by
      simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := E) ht.1)
    _ ≤ ∫ _ in 0..t, d.factorRemainderBound * M^2 :=
      intervalIntegral.integral_mono_on ht.1 hE.abs intervalIntegrable_const (fun s hs =>
        d.abs_kernel_sub_linear_le hs.1 hs.2 ht.2 (hbBand s ⟨hs.1, hs.2.trans ht.2⟩).1
          (hcBand s ⟨hs.1, hs.2.trans ht.2⟩).1 (hM s ⟨hs.1, hs.2.trans ht.2⟩))
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The market rate itself has the uniform second-order bound obtained
by combining the local change of leverage with the nonlocal first
variation. The constant retains the maturity prefix. -/
theorem abs_marketRate_linear_remainder_le {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 d.T, |c t-b t| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    |c t * d.rateFactor c t - b t * d.rateFactor b t -
      d.linearMarketRate b (fun s => c s-b s) t| ≤
        t * (d.kernelLipschitz + d.bUpper * d.factorRemainderBound) * M^2 := by
  let L := ∫ s in 0..t, d.linearKernel b s t * (c s-b s)
  let Δ := d.rateFactor c t - d.rateFactor b t
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM t ht)
  have hB := hbBand t ht
  have hB₀ : 0 ≤ b t := d.bLower_pos.le.trans hB.1
  have hRate : |Δ| ≤ d.kernelLipschitz * (t * M) := by
    refine (d.abs_rateFactor_sub_le hc hb hcBand hbBand ht).trans ?_
    apply mul_le_mul_of_nonneg_left _ d.kernelLipschitz_nonneg
    have hh := intervalIntegral.integral_mono_on ht.1
      (d.abs_sub_intervalIntegrable hc hb hcBand hbBand ht) (intervalIntegrable_const (c := M))
      (fun s hs => hM s ⟨hs.1, hs.2.trans ht.2⟩)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hh
  have hRem : |Δ-L| ≤ t * (d.factorRemainderBound * M^2) :=
    d.abs_rateFactor_linear_remainder_le hb hc hbBand hcBand hM ht
  have he : c t * d.rateFactor c t - b t * d.rateFactor b t -
      d.linearMarketRate b (fun s => c s-b s) t =
      (c t-b t) * Δ + b t * (Δ-L) := by
    dsimp only [linearMarketRate, Δ, L]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hB₀]
  calc
    _ ≤ M * (d.kernelLipschitz * (t * M)) +
      d.bUpper * (t * (d.factorRemainderBound * M^2)) :=
      add_le_add (mul_le_mul (hM t ht) hRate (abs_nonneg _) hM₀)
        (mul_le_mul hB.2 hRem (abs_nonneg _) d.bUpper_pos.le)
    _ = _ := by ring

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
