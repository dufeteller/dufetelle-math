/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Passing a square-integrable weighted price field to ordinary local integrability. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A positive lower bound of a density on a set controls ordinary
restricted measure by the global weighted measure. -/
theorem restrict_le_smul_priceDensity {w : ℝ → ℝ} (hw : Measurable w)
    {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ} (hc : 0 < c) (hlo : ∀ x ∈ s, c ≤ w x) :
    volume.restrict s ≤ (ENNReal.ofReal c)⁻¹ • volume.withDensity (ENNReal.ofReal ∘ w) := by
  rw [← withDensity_indicator_one (μ := volume) hs,
    ← withDensity_smul _ (ENNReal.measurable_ofReal.comp hw)]
  apply withDensity_mono
  apply ae_of_all
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    calc
      1 = (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c :=
        (ENNReal.inv_mul_cancel (by simpa using hc) ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hlo x hx))
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- Weighted square integrability implies ordinary square integrability
on a set with a strictly positive lower density bound. -/
theorem memLp_restrict_of_priceDensity {w f : ℝ → ℝ} (hw : Measurable w)
    {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ} (hc : 0 < c) (hlo : ∀ x ∈ s, c ≤ w x)
    (hf : MemLp f 2 (volume.withDensity (ENNReal.ofReal ∘ w))) :
    MemLp f 2 (volume.restrict s) := by
  have hInv : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simpa using hc)
  exact (hf.smul_measure hInv).mono_measure (restrict_le_smul_priceDensity hw hs hc hlo)

/-- A continuous strictly positive price localization weight imposes the
ordinary local integrability required to test the weak price derivative. -/
theorem locallyIntegrable_of_memLp_priceDensity {w f : ℝ → ℝ} (hw : Continuous w)
    (hwpos : ∀ x, 0 < w x) (hf : MemLp f 2 (volume.withDensity (ENNReal.ofReal ∘ w))) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  by_cases hn : s.Nonempty
  · obtain ⟨x,_,hx⟩ := hs.exists_isMinOn hn hw.continuousOn
    let _ : IsFiniteMeasure (volume.restrict s) := ⟨by simpa only [Measure.restrict_apply_univ] using hs.measure_lt_top⟩
    exact (memLp_restrict_of_priceDensity hw.measurable hs.measurableSet (hwpos x) (fun y hy => hx hy) hf).integrable (by norm_num)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact integrableOn_empty

end DufetelleMath.Analysis
