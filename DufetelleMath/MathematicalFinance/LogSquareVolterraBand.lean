/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The invariant band for the positive log-square Volterra equation. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Bounded measurable representatives of the coefficients, with the
positivity required on the chronological triangle and its time horizon. -/
structure LogSquareVolterraData where
  T : ℝ
  T_nonneg : 0 ≤ T
  m : ℝ → ℝ
  g : ℝ → ℝ
  drift : ℝ × ℝ → ℝ
  leverage : ℝ × ℝ → ℝ
  mLower : ℝ
  mUpper : ℝ
  gLower : ℝ
  gUpper : ℝ
  driftUpper : ℝ
  leverageUpper : ℝ
  mLower_pos : 0 < mLower
  gLower_pos : 0 < gLower
  driftUpper_nonneg : 0 ≤ driftUpper
  leverageUpper_nonneg : 0 ≤ leverageUpper
  measurable_m : Measurable m
  measurable_g : Measurable g
  measurable_drift : Measurable drift
  measurable_leverage : Measurable leverage
  m_mem (t : ℝ) : t ∈ Icc 0 T → m t ∈ Icc mLower mUpper
  g_mem (t : ℝ) : t ∈ Icc 0 T → g t ∈ Icc gLower gUpper
  drift_mem (s t : ℝ) : 0 ≤ s → s ≤ t → t ≤ T → drift (s,t) ∈ Icc 0 driftUpper
  leverage_mem (s t : ℝ) : 0 ≤ s → s ≤ t → t ≤ T → leverage (s,t) ∈ Icc 0 leverageUpper

namespace LogSquareVolterraData

variable (d : LogSquareVolterraData)

noncomputable def bUpper : ℝ := d.gUpper / d.mLower

noncomputable def fUpper : ℝ :=
  d.mUpper + d.T * (d.driftUpper * d.bUpper + d.leverageUpper * Real.sqrt d.bUpper)

noncomputable def bLower : ℝ := d.gLower / d.fUpper

/-- The factor multiplying the calibrated leverage in the maturity rate. -/
noncomputable def rateFactor (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  d.m t + ∫ s in 0..t, d.drift (s,t) * b s + d.leverage (s,t) * Real.sqrt (b s)

noncomputable def update (b : ℝ → ℝ) (t : ℝ) : ℝ := d.g t / d.rateFactor b t

theorem bUpper_pos : 0 < d.bUpper :=
  div_pos (d.gLower_pos.trans_le ((d.g_mem 0 ⟨le_rfl, d.T_nonneg⟩).1.trans
    (d.g_mem 0 ⟨le_rfl, d.T_nonneg⟩).2)) d.mLower_pos

theorem mLower_le_fUpper : d.mLower ≤ d.fUpper := by
  have hm := (d.m_mem 0 ⟨le_rfl, d.T_nonneg⟩).1.trans (d.m_mem 0 ⟨le_rfl, d.T_nonneg⟩).2
  exact hm.trans (le_add_of_nonneg_right (mul_nonneg d.T_nonneg (add_nonneg
    (mul_nonneg d.driftUpper_nonneg d.bUpper_pos.le)
    (mul_nonneg d.leverageUpper_nonneg (Real.sqrt_nonneg _)))))

theorem fUpper_pos : 0 < d.fUpper := d.mLower_pos.trans_le d.mLower_le_fUpper

theorem bLower_pos : 0 < d.bLower := div_pos d.gLower_pos d.fUpper_pos

theorem bLower_le_bUpper : d.bLower ≤ d.bUpper := by
  have hg := (d.g_mem 0 ⟨le_rfl,d.T_nonneg⟩).1.trans (d.g_mem 0 ⟨le_rfl,d.T_nonneg⟩).2
  exact div_le_div₀ (d.gLower_pos.le.trans hg) hg d.mLower_pos d.mLower_le_fUpper

theorem intervalIntegrable_kernel {b : ℝ → ℝ} (hb : Measurable b)
    (hBound : ∀ t ∈ Icc 0 d.T, b t ∈ Icc 0 d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    IntervalIntegrable (fun s => d.drift (s,t) * b s + d.leverage (s,t) * Real.sqrt (b s))
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hM : Measurable (fun s => d.drift (s,t) * b s + d.leverage (s,t) * Real.sqrt (b s)) :=
    ((d.measurable_drift.comp (measurable_id.prodMk measurable_const)).mul hb).add
      ((d.measurable_leverage.comp (measurable_id.prodMk measurable_const)).mul (Real.continuous_sqrt.measurable.comp hb))
  refine Integrable.of_bound hM.aestronglyMeasurable
    (d.driftUpper * d.bUpper + d.leverageUpper * Real.sqrt d.bUpper) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hds := d.drift_mem s t hs.1.le hs.2 ht.2
  have hcs := d.leverage_mem s t hs.1.le hs.2 ht.2
  have hbs := hBound s ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg hds.1 hbs.1)
    (mul_nonneg hcs.1 (Real.sqrt_nonneg _)))]
  exact add_le_add (mul_le_mul hds.2 hbs.2 hbs.1 d.driftUpper_nonneg)
    (mul_le_mul hcs.2 (Real.sqrt_le_sqrt hbs.2) (Real.sqrt_nonneg _) d.leverageUpper_nonneg)

/-- For any nonnegative leverage in the upper band, the rate factor is
bounded between the market lower mean and the exact upper budget in §22.2. -/
theorem rateFactor_mem {b : ℝ → ℝ} (hb : Measurable b)
    (hBound : ∀ t ∈ Icc 0 d.T, b t ∈ Icc 0 d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.rateFactor b t ∈ Icc d.mLower d.fUpper := by
  let K := fun s => d.drift (s,t) * b s + d.leverage (s,t) * Real.sqrt (b s)
  let M := d.driftUpper * d.bUpper + d.leverageUpper * Real.sqrt d.bUpper
  have hM : 0 ≤ M := add_nonneg (mul_nonneg d.driftUpper_nonneg d.bUpper_pos.le)
    (mul_nonneg d.leverageUpper_nonneg (Real.sqrt_nonneg _))
  have hK := d.intervalIntegrable_kernel hb hBound ht
  have hPoint (s : ℝ) (hs : s ∈ Icc 0 t) : K s ∈ Icc 0 M := by
    have hds := d.drift_mem s t hs.1 hs.2 ht.2
    have hcs := d.leverage_mem s t hs.1 hs.2 ht.2
    have hbs := hBound s ⟨hs.1, hs.2.trans ht.2⟩
    exact ⟨add_nonneg (mul_nonneg hds.1 hbs.1) (mul_nonneg hcs.1 (Real.sqrt_nonneg _)),
      add_le_add (mul_le_mul hds.2 hbs.2 hbs.1 d.driftUpper_nonneg)
        (mul_le_mul hcs.2 (Real.sqrt_le_sqrt hbs.2) (Real.sqrt_nonneg _) d.leverageUpper_nonneg)⟩
  have h₀ : 0 ≤ ∫ s in 0..t, K s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs => (hPoint s hs).1
  have h₁ : (∫ s in 0..t, K s) ≤ t * M := by
    have h := intervalIntegral.integral_mono_on ht.1 hK (intervalIntegrable_const (c := M))
      (fun s hs => (hPoint s hs).2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  exact ⟨(d.m_mem t ht).1.trans (le_add_of_nonneg_right h₀),
    add_le_add (d.m_mem t ht).2 (h₁.trans (mul_le_mul_of_nonneg_right ht.2 hM))⟩

/-- The manuscript's quotient iteration preserves its exact two-sided band. -/
theorem update_mem {b : ℝ → ℝ} (hb : Measurable b)
    (hBound : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.update b t ∈ Icc d.bLower d.bUpper := by
  have hf := d.rateFactor_mem hb (fun s hs => ⟨d.bLower_pos.le.trans (hBound s hs).1,
    (hBound s hs).2⟩) ht
  have hg := d.g_mem t ht
  exact ⟨div_le_div₀ (d.gLower_pos.le.trans hg.1) hg.1 (d.mLower_pos.trans_le hf.1) hf.2,
    div_le_div₀ (d.gLower_pos.le.trans (hg.1.trans hg.2)) hg.2 d.mLower_pos hf.1⟩

/-- The factor estimate uses the derivative of the positive square root at
the bottom of the band. -/
noncomputable def kernelLipschitz : ℝ :=
  d.driftUpper + d.leverageUpper / (2 * Real.sqrt d.bLower)

theorem kernelLipschitz_nonneg : 0 ≤ d.kernelLipschitz :=
  add_nonneg d.driftUpper_nonneg (div_nonneg d.leverageUpper_nonneg
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))

private theorem abs_sqrt_sub_le {l x y : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / (2 * Real.sqrt l) := by
  have hp := Real.sqrt_pos.mpr hl
  have hs : 0 < 2 * Real.sqrt l := by positivity
  have hh : 2 * Real.sqrt l ≤ Real.sqrt x + Real.sqrt y := by
    linarith only [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy]
  apply (le_div_iff₀ hs).mpr
  calc
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = |x - y| := by
      rw [← abs_of_nonneg (hs.le.trans hh), ← abs_mul]
      congr 1
      nlinarith only [Real.sq_sqrt (hl.le.trans hx), Real.sq_sqrt (hl.le.trans hy)]

/-- Pointwise Lipschitz bound for the kernel contribution on the positive band. -/
theorem kernel_abs_sub_le {s t x y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d.T)
    (hx : d.bLower ≤ x) (hy : d.bLower ≤ y) :
    |(d.drift (s,t) * x + d.leverage (s,t) * Real.sqrt x) -
      (d.drift (s,t) * y + d.leverage (s,t) * Real.sqrt y)| ≤ d.kernelLipschitz * |x-y| := by
  have hB := d.drift_mem s t hs hst ht
  have hC := d.leverage_mem s t hs hst ht
  have hS := abs_sqrt_sub_le d.bLower_pos hx hy
  rw [show (d.drift (s,t) * x + d.leverage (s,t) * Real.sqrt x) -
      (d.drift (s,t) * y + d.leverage (s,t) * Real.sqrt y) =
      d.drift (s,t) * (x-y) + d.leverage (s,t) * (Real.sqrt x-Real.sqrt y) from by ring]
  calc
    _ ≤ |d.drift (s,t) * (x-y)| + |d.leverage (s,t) * (Real.sqrt x-Real.sqrt y)| :=
      abs_add_le _ _
    _ ≤ d.driftUpper * |x-y| + d.leverageUpper * (|x-y| / (2 * Real.sqrt d.bLower)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hB.1, abs_of_nonneg hC.1]
      exact add_le_add (mul_le_mul_of_nonneg_right hB.2 (abs_nonneg _))
        (mul_le_mul hC.2 hS (abs_nonneg _) d.leverageUpper_nonneg)
    _ = d.kernelLipschitz * |x-y| := by unfold kernelLipschitz; ring

theorem abs_sub_intervalIntegrable {b c : ℝ → ℝ} (hb : Measurable b)
    (hc : Measurable c) (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    IntervalIntegrable (fun s => |b s-c s|) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.of_bound (continuous_abs.measurable.comp (hb.sub hc)).aestronglyMeasurable d.bUpper ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Icc 0 d.T := ⟨hs.1.le, hs.2.trans ht.2⟩
  have hB := hbBand s hs'
  have hC := hcBand s hs'
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  exact ⟨by linarith only [hB.1, hC.2, d.bLower_pos], by linarith only [hB.2, hC.1, d.bLower_pos]⟩

/-- The difference of two rate factors is bounded by the integrated prior
difference of their leverages. -/
theorem abs_rateFactor_sub_le {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    |d.rateFactor b t-d.rateFactor c t| ≤ d.kernelLipschitz * (∫ s in 0..t, |b s-c s|) := by
  let K := fun (f : ℝ → ℝ) s => d.drift (s,t) * f s + d.leverage (s,t) * Real.sqrt (f s)
  have hIb : IntervalIntegrable (K b) volume 0 t :=
    d.intervalIntegrable_kernel hb (fun s hs => ⟨d.bLower_pos.le.trans (hbBand s hs).1,(hbBand s hs).2⟩) ht
  have hIc : IntervalIntegrable (K c) volume 0 t :=
    d.intervalIntegrable_kernel hc (fun s hs => ⟨d.bLower_pos.le.trans (hcBand s hs).1,(hcBand s hs).2⟩) ht
  have hI := d.abs_sub_intervalIntegrable hb hc hbBand hcBand ht
  change |(d.m t + ∫ s in 0..t, K b s) - (d.m t + ∫ s in 0..t, K c s)| ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hIb hIc]
  calc
    _ ≤ ∫ s in 0..t, |K b s-K c s| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := fun s => K b s-K c s) ht.1)
    _ ≤ ∫ s in 0..t, d.kernelLipschitz * |b s-c s| :=
      intervalIntegral.integral_mono_on ht.1 (hIb.sub hIc).abs (hI.const_mul _)
        (fun s hs => d.kernel_abs_sub_le hs.1 hs.2 ht.2
          (hbBand s ⟨hs.1, hs.2.trans ht.2⟩).1 (hcBand s ⟨hs.1, hs.2.trans ht.2⟩).1)
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- The single-step Volterra Lipschitz estimate with the constants in
the proof of Theorem 22.2. -/
theorem abs_update_sub_le {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    |d.update b t-d.update c t| ≤ (d.gUpper * d.kernelLipschitz / d.mLower^2) *
      ∫ s in 0..t, |b s-c s| := by
  have hB := d.rateFactor_mem hb (fun s hs => ⟨d.bLower_pos.le.trans (hbBand s hs).1,(hbBand s hs).2⟩) ht
  have hC := d.rateFactor_mem hc (fun s hs => ⟨d.bLower_pos.le.trans (hcBand s hs).1,(hcBand s hs).2⟩) ht
  have hBp := d.mLower_pos.trans_le hB.1
  have hCp := d.mLower_pos.trans_le hC.1
  have hg := d.g_mem t ht
  have hg₀ := d.gLower_pos.le.trans hg.1
  have hF := d.abs_rateFactor_sub_le hb hc hbBand hcBand ht
  have hI : 0 ≤ ∫ s in 0..t, |b s-c s| :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _
  have hDen : d.mLower^2 ≤ d.rateFactor b t * d.rateFactor c t := by
    rw [sq]
    exact mul_le_mul hB.1 hC.1 d.mLower_pos.le hBp.le
  unfold update
  rw [div_sub_div _ _ hBp.ne' hCp.ne', mul_comm (d.rateFactor b t) (d.g t), ← mul_sub,
    abs_div, abs_mul, abs_of_nonneg hg₀,
    abs_of_pos (mul_pos hBp hCp), abs_sub_comm (d.rateFactor c t) (d.rateFactor b t)]
  calc
    _ ≤ (d.gUpper * (d.kernelLipschitz * ∫ s in 0..t, |b s-c s|)) / d.mLower^2 :=
      div_le_div₀ (mul_nonneg (hg₀.trans hg.2) (mul_nonneg d.kernelLipschitz_nonneg hI))
        (mul_le_mul hg.2 hF (abs_nonneg _) (hg₀.trans hg.2)) (sq_pos_of_pos d.mLower_pos) hDen
    _ = _ := by ring

/-- Use a fixed representative outside the time horizon so that the
Volterra step acts on measurable functions on the whole real axis. -/
noncomputable def bandUpdate (b : ℝ → ℝ) : ℝ → ℝ :=
  (Icc 0 d.T).piecewise (d.update b) (fun _ => d.bLower)

/-- A measurable representative of the Volterra factor agrees with
its interval integral throughout the time horizon. -/
theorem exists_measurable_rateFactor_eq {b : ℝ → ℝ} (hb : Measurable b) :
    ∃ f : ℝ → ℝ, Measurable f ∧ EqOn f (d.rateFactor b) (Icc 0 d.T) := by
  let A : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 ≤ z.2}
  let K := fun z : ℝ × ℝ =>
    d.drift z * b z.1 + d.leverage z * Real.sqrt (b z.1)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)
  have hK : Measurable K :=
    (d.measurable_drift.mul (hb.comp measurable_fst)).add
      (d.measurable_leverage.mul (Real.continuous_sqrt.measurable.comp (hb.comp measurable_fst)))
  have hM : Measurable (fun t => ∫ s, A.indicator K (s,t) ∂volume) :=
    (hK.indicator hA).stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨fun t => d.m t + ∫ s, A.indicator K (s,t) ∂volume,
    d.measurable_m.add hM, ?_⟩
  intro t ht
  rw [rateFactor, intervalIntegral.integral_of_le ht.1, ← integral_indicator measurableSet_Ioc]
  rfl

theorem measurable_bandUpdate {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (d.bandUpdate b) := by
  obtain ⟨f, hf, he⟩ := d.exists_measurable_rateFactor_eq hb
  have hEq : d.bandUpdate b = (Icc 0 d.T).piecewise (fun t => d.g t / f t) (fun _ => d.bLower) := by
    funext t
    by_cases ht : t ∈ Icc 0 d.T
    · simp only [bandUpdate, piecewise_eq_of_mem _ _ _ ht, update, he ht]
    · simp only [bandUpdate, piecewise_eq_of_notMem _ _ _ ht]
  rw [hEq]
  exact (d.measurable_g.div hf).piecewise measurableSet_Icc measurable_const

theorem bandUpdate_mem {b : ℝ → ℝ} (hb : Measurable b)
    (hBound : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.bandUpdate b t ∈ Icc d.bLower d.bUpper := by
  rw [bandUpdate, piecewise_eq_of_mem _ _ _ ht]
  exact d.update_mem hb hBound ht

theorem mLower_le_rateFactor_of_nonneg {b : ℝ → ℝ}
    (hPos : ∀ t ∈ Icc 0 d.T, 0 ≤ b t) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.mLower ≤ d.rateFactor b t := by
  have hIntegral : 0 ≤ ∫ s in 0..t, d.drift (s,t) * b s + d.leverage (s,t) * Real.sqrt (b s) := by
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact add_nonneg
      (mul_nonneg (d.drift_mem s t hs.1 hs.2 ht.2).1 (hPos s ⟨hs.1, hs.2.trans ht.2⟩))
      (mul_nonneg (d.leverage_mem s t hs.1 hs.2 ht.2).1 (Real.sqrt_nonneg _))
  exact (d.m_mem t ht).1.trans (le_add_of_nonneg_right hIntegral)

/-- All positive solutions of the original equation necessarily lie in
the same two-sided band as the Picard iterates. -/
theorem mem_band_of_market_rate {b : ℝ → ℝ} (hb : Measurable b)
    (hPos : ∀ t ∈ Icc 0 d.T, 0 ≤ b t)
    (hEq : ∀ t ∈ Icc 0 d.T, b t * d.rateFactor b t = d.g t)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    b t ∈ Icc d.bLower d.bUpper := by
  have hFixed (t : ℝ) (ht : t ∈ Icc 0 d.T) : b t = d.update b t :=
    (eq_div_iff (d.mLower_pos.trans_le (d.mLower_le_rateFactor_of_nonneg hPos ht)).ne').mpr (hEq t ht)
  have hUpper (t : ℝ) (ht : t ∈ Icc 0 d.T) : b t ≤ d.bUpper := by
    rw [hFixed t ht]
    exact div_le_div₀ (d.gLower_pos.le.trans ((d.g_mem t ht).1.trans (d.g_mem t ht).2))
      (d.g_mem t ht).2 d.mLower_pos (d.mLower_le_rateFactor_of_nonneg hPos ht)
  have hF := d.rateFactor_mem hb (fun s hs => ⟨hPos s hs, hUpper s hs⟩) ht
  exact ⟨(div_le_div₀ (d.gLower_pos.le.trans (d.g_mem t ht).1) (d.g_mem t ht).1
    (d.mLower_pos.trans_le hF.1) hF.2).trans_eq (hFixed t ht).symm, hUpper t ht⟩

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
