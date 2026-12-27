/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraPicard

/-! Almost-everywhere input data for the log-square Volterra equation. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The factor in the Volterra rate formed directly from the market data. -/
noncomputable def logSquareVolterraRateFactor (m : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ)
    (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  m t + ∫ s in 0..t, B₂ (s,t) * b s + C (s,t) * Real.sqrt (b s)

private def clip (lower upper x : ℝ) : ℝ := max lower (min upper x)

private theorem measurable_clip {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (lo hi : ℝ) : Measurable (fun x => clip lo hi (f x)) :=
  measurable_const.max (measurable_const.min hf)

private theorem clip_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clip lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem clip_eq {lo hi x : ℝ} (h : x ∈ Icc lo hi) : clip lo hi x = x := by
  rw [clip, min_eq_right h.2, max_eq_right h.1]

/-- The log-square market equation with almost-everywhere bounds
determines a positive bounded measurable leverage, unique almost
everywhere. The market curve derivative and both original kernels
are used in the asserted balance. -/
theorem exists_logSquareVolterra_leverage_ae {T : ℝ} (hT : 0 ≤ T)
    (m g : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ) (hm : Measurable m) (hg : Measurable g)
    (hB₂ : Measurable B₂) (hC : Measurable C)
    {mLower mUpper gLower gUpper BUpper CUpper : ℝ}
    (hm₀ : 0 < mLower) (hg₀ : 0 < gLower) (hm₁ : mLower ≤ mUpper) (hg₁ : gLower ≤ gUpper)
    (hB₁ : 0 ≤ BUpper) (hC₁ : 0 ≤ CUpper)
    (hmBound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), m t ∈ Icc mLower mUpper)
    (hgBound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t ∈ Icc gLower gUpper)
    (hKernel : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)),
      z.1 < z.2 → B₂ z ∈ Icc 0 BUpper ∧ C z ∈ Icc 0 CUpper) :
    let bUpper := gUpper / mLower
    let bLower := gLower / (mUpper + T * (BUpper * bUpper + CUpper * Real.sqrt bUpper))
    ∃ b : ℝ → ℝ, Measurable b ∧ (∀ t ∈ Icc 0 T, b t ∈ Icc bLower bUpper) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), b t * logSquareVolterraRateFactor m B₂ C b t = g t) ∧
      (∀ c : ℝ → ℝ, Measurable c →
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ c t) →
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), c t * logSquareVolterraRateFactor m B₂ C c t = g t) →
        c =ᵐ[volume.restrict (Ioc 0 T)] b) := by
  let d : LogSquareVolterraData := {
    T := T
    T_nonneg := hT
    m := fun t => clip mLower mUpper (m t)
    g := fun t => clip gLower gUpper (g t)
    drift := fun z => clip 0 BUpper (B₂ z)
    leverage := fun z => clip 0 CUpper (C z)
    mLower := mLower
    mUpper := mUpper
    gLower := gLower
    gUpper := gUpper
    driftUpper := BUpper
    leverageUpper := CUpper
    mLower_pos := hm₀
    gLower_pos := hg₀
    driftUpper_nonneg := hB₁
    leverageUpper_nonneg := hC₁
    measurable_m := measurable_clip hm _ _
    measurable_g := measurable_clip hg _ _
    measurable_drift := measurable_clip hB₂ _ _
    measurable_leverage := measurable_clip hC _ _
    m_mem := fun _ _ => clip_mem hm₁ _
    g_mem := fun _ _ => clip_mem hg₁ _
    drift_mem := fun _ _ _ _ _ => clip_mem hB₁ _
    leverage_mem := fun _ _ _ _ _ => clip_mem hC₁ _ }
  let ν := volume.restrict (Ioc 0 T)
  have hcM : d.m =ᵐ[ν] m := hmBound.mono fun _ hr => clip_eq hr
  have hcG : d.g =ᵐ[ν] g := hgBound.mono fun _ hr => clip_eq hr
  have hSection : ∀ᵐ t ∂ν, ∀ᵐ s ∂ν, s < t → d.drift (s,t) = B₂ (s,t) ∧ d.leverage (s,t) = C (s,t) := by
    have hRect := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hKernel
    exact (Measure.ae_ae_of_ae_prod hRect).mono fun _ ht => ht.mono fun _ hs hst =>
      ⟨clip_eq (hs hst).1, clip_eq (hs hst).2⟩
  have hRate (b : ℝ → ℝ) : d.rateFactor b =ᵐ[ν] logSquareVolterraRateFactor m B₂ C b := by
    filter_upwards [hcM, hSection, ae_restrict_mem measurableSet_Ioc] with t hmt hSect ht
    unfold LogSquareVolterraData.rateFactor logSquareVolterraRateFactor
    rw [hmt]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    apply integral_congr_ae
    have hSub : volume.restrict (Ioc 0 t) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    filter_upwards [hSect.filter_mono (ae_mono hSub), ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne t)] with s hst hs hne
    obtain ⟨heB, heC⟩ := hst (hs.2.lt_of_ne hne)
    rw [heB, heC]
  obtain ⟨b, hb, hBand, hBalance, hUnique⟩ := d.exists_market_rate_with_ae_uniqueness
  refine ⟨b, hb, hBand, ?_, ?_⟩
  · filter_upwards [hRate b, hcG, ae_restrict_mem measurableSet_Ioc] with t ht htG htI
    rw [← ht, ← htG]
    exact hBalance t ⟨htI.1.le, htI.2⟩
  · intro c hc hPos hEq
    apply hUnique c hc hPos
    filter_upwards [hRate c, hcG, hEq] with t ht htG htEq
    rw [ht, htG, htEq]

end DufetelleMath.MathematicalFinance
