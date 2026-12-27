/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.LocalBallMaximal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import LSV.StrongExistence.PriceMarginalRepresentative

/-! The maximal spatial energy evaluated along a prescribed price marginal. -/

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV

/-- The maximal spatial energy times the amplitude is integrable along a
price with a bounded local marginal density, when the two time envelopes
are square integrable. This is the occupation estimate used in (15.11). -/
theorem price_marginal_maximal_lintegral_ne_top
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν] (X : ℝ → Ω → ℝ)
    (hX : Measurable (fun w : ℝ × Ω => X w.1 w.2))
    (q f : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (hf : Measurable f)
    (A : ℝ → ℝ≥0∞) (hA : Measurable A) (J : Set ℝ) (hJ : MeasurableSet J)
    (hJfin : volume J ≠ ∞) {R p : ℝ} (hp : 1 < p) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hMarg : ∀ᵐ s ∂ν, μ.map (X s) = volume.withDensity (fun x => q (s, x)))
    (hBound : ∀ᵐ s ∂ν, ∀ᵐ x ∂volume.restrict J, q (s, x) ≤ c)
    (hfin : ∀ᵐ s ∂ν, (∫⁻ x, f (s, x)) ≠ ∞)
    (hA₂ : (∫⁻ s, (A s)^2 ∂ν) ≠ ∞)
    (hB₂ : (∫⁻ s, ((1 + ∫⁻ x, f (s, x)) ^ (1 / p))^2 ∂ν) ≠ ∞) :
    (∫⁻ w : ℝ × Ω, A w.1 * (J.indicator (fun x =>
      localBallMaximal R (fun y => f (w.1, y)) x ^ (1 / p))) (X w.1 w.2) ∂ν.prod μ) ≠ ∞ := by
  let G := fun w : ℝ × ℝ => localBallMaximal R (fun y => f (w.1, y)) w.2 ^ (1 / p)
  let C := volume J + 4 * ENNReal.ofReal (1 / (p - 1))
  let B := fun s => (1 + ∫⁻ x, f (s, x)) ^ (1 / p)
  have hG : Measurable G := (measurable_localBallMaximal R f hf).pow_const _
  have hB : Measurable B := (measurable_const.add (hf.lintegral_prod_right' (ν := volume))).pow_const _
  have hABm : Measurable (fun s => A s * B s) := hA.mul hB
  have hCfin : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hJfin, ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  have hAB : (∫⁻ s, A s * B s ∂ν) ≠ ∞ := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hA.aemeasurable hB.aemeasurable
    have H' : (∫⁻ s, A s * B s ∂ν) ≤ (∫⁻ s, (A s)^2 ∂ν) ^ (1 / (2 : ℝ)) *
        (∫⁻ s, (B s)^2 ∂ν) ^ (1 / (2 : ℝ)) := by simpa only [Pi.mul_apply, ENNReal.rpow_two] using H
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA₂)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB₂)) H'
  have hbound : (∫⁻ s, A s * (∫⁻ x in J, G (s, x)) ∂ν) ≤ C * ∫⁻ s, A s * B s ∂ν := by
    rw [← lintegral_const_mul C hABm]
    apply lintegral_mono_ae
    filter_upwards [hfin] with s hfin
    rw [← mul_left_comm (A s), mul_comm C (B s)]
    gcongr
    exact lintegral_localBallMaximal_root_le R (fun x => f (s, x))
      (hf.comp (measurable_const.prodMk measurable_id)) hfin hp J
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top hCfin hAB))
    ((price_marginal_lintegral_le_of_density_bound μ ν X hX q G hq hG A hA J hJ c hMarg hBound).trans (by
      gcongr))

end LSV
