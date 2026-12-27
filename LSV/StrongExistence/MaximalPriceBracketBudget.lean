/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MaximalPrimitiveSlope
import LSV.StrongExistence.MaximalPriceOccupation
import LSV.StrongExistence.PriceComparisonBudget

/-! The maximal bound for the squared gap of the actual pair of
exponential-price diffusion coefficients. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace LSV

/-- On a good section the bracket density of the diffusion gap obeys
(15.11). A single one-sided maximal bound suffices at any two endpoints
where that bound is finite. -/
theorem squared_price_bracket_gap_of_maximal
    {p R Rmax x y C L A : ℝ} (hp : 1 < p) (hR : 2 * |x - y| ≤ Rmax)
    (hx : -R ≤ x) (hy : -R ≤ y) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (D F : ℝ → ℝ) (hD : Measurable D) (hi : IntervalIntegrable D volume x y)
    (hf : F y - F x = ∫ s in x..y, D s)
    (Kx Ky : ℝ × ℝ) (hKx : ‖Kx‖ ≤ C) (hKy : ‖Ky‖ ≤ C)
    (hK : ‖Kx - Ky‖ ≤ L * |x - y|) (hFx : |F x| ≤ A) (hFy : |F y| ≤ A) :
    let M := localBallMaximal Rmax (fun z => ENNReal.ofReal |D z| ^ p) x ^ (1 / p)
    let σx := F x • Kx
    let σy := F y • Ky
    M ≠ ∞ →
      (σx.1 - σy.1)^2 + (σx.2 - σy.2)^2 ≤
        |Real.exp x - Real.exp y| * (4 * C * Real.exp R * (A * (C * (4 * M.toReal) + L * A))) := by
  intro M σx σy hM
  have hC : 0 ≤ C := (norm_nonneg Kx).trans hKx
  have hF : |F x - F y| ≤ |x - y| * (4 * M.toReal) := by
    have H := primitive_abs_increment_le_maximal_root hp hR D F hD hi hf
    change ENNReal.ofReal |F y - F x| ≤ ENNReal.ofReal (4 * |x - y|) * M at H
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity)] at H
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
    rw [abs_sub_comm] at h
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have h := squared_price_diffusion_gap_of_prefactor R x y C L A (4 * M.toReal) Kx Ky (F x) (F y)
    hx hy hL hA (by positivity) hKx hKy hK hFx hFy hF
  change ‖σx - σy‖^2 ≤ _ at h
  have hfst : (σx.1 - σy.1)^2 ≤ ‖σx - σy‖^2 := by
    rw [← sq_abs (σx.1 - σy.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hsnd : (σx.2 - σy.2)^2 ≤ ‖σx - σy‖^2 := by
    rw [← sq_abs (σx.2 - σy.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  calc
    _ ≤ ‖σx - σy‖^2 + ‖σx - σy‖^2 := add_le_add hfst hsnd
    _ ≤ _ := by linarith only [h, show
        |Real.exp x - Real.exp y| * (4 * C * Real.exp R * (A * (C * (4 * M.toReal) + L * A))) =
        2 * ((2 * C * Real.exp R) * |Real.exp x - Real.exp y| *
          (A * (C * (4 * M.toReal) + L * A))) by ring]

/-- The nonnegative envelope of the pointwise bracket bound is integrable
along the price on every interval where the marginal is locally bounded. -/
theorem integrable_maximal_price_bracket_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν] (X : ℝ → Ω → ℝ)
    (hX : Measurable (fun w : ℝ × Ω => X w.1 w.2))
    (q f : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (hf : Measurable f)
    (A : ℝ → ℝ) (hA : Measurable A) (hA₀ : ∀ t, 0 ≤ A t)
    (J : Set ℝ) (hJ : MeasurableSet J) (hJfin : volume J ≠ ∞)
    {R Rmax p C L : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hMarg : ∀ᵐ t ∂ν, μ.map (X t) = volume.withDensity (fun x => q (t,x)))
    (hBound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, q (t,x) ≤ c)
    (hfin : ∀ᵐ t ∂ν, (∫⁻ x, f (t,x)) ≠ ∞)
    (hA₂ : (∫⁻ t, (ENNReal.ofReal (A t))^2 ∂ν) ≠ ∞)
    (hB₂ : (∫⁻ t, ((1 + ∫⁻ x, f (t,x)) ^ (1 / p))^2 ∂ν) ≠ ∞) :
    let M := fun w : ℝ × Ω => J.indicator
      (fun x => localBallMaximal Rmax (fun z => f (w.1,z)) x ^ (1 / p)) (X w.1 w.2)
    Integrable (fun w : ℝ × Ω =>
        4 * C * Real.exp R * (A w.1 * (C * (4 * (M w).toReal) + L * A w.1))) (ν.prod μ) ∧
      ∀ᵐ w : ℝ × Ω ∂ν.prod μ, M w ≠ ∞ := by
  intro M
  have hM : Measurable M := by
    have hm := (((measurable_localBallMaximal Rmax f hf).pow_const (1 / p)).comp
      (measurable_fst.prodMk hX) : Measurable _)
    change Measurable (fun w => Set.indicator ((fun w : ℝ × Ω => X w.1 w.2) ⁻¹' J)
      (fun w => localBallMaximal Rmax (fun z => f (w.1,z)) (X w.1 w.2) ^ (1 / p)) w)
    exact hm.indicator (hX hJ)
  have hF (A' : ℝ → ℝ≥0∞) (hAm : Measurable A')
      (hA' : (∫⁻ t, (A' t)^2 ∂ν) ≠ ∞) :
      (∫⁻ w, A' w.1 * M w ∂ν.prod μ) ≠ ∞ :=
    price_marginal_maximal_lintegral_ne_top μ ν X hX q f hq hf A' hAm J hJ hJfin hp c hc
      hMarg hBound hfin hA' hB₂
  have hOne : (∫⁻ t : ℝ, (1 : ℝ≥0∞)^2 ∂ν) ≠ ∞ := by
    apply ne_top_of_le_ne_top hB₂
    apply lintegral_mono
    intro t
    rw [one_pow]
    have hbase : 1 ≤ (1 + (∫⁻ x, f (t,x))) ^ (1 / p) := by
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
        (show (1 : ℝ≥0∞) ≤ 1 + (∫⁻ x, f (t,x)) from le_self_add)
        (show 0 ≤ 1 / p by positivity)
    simpa only [one_pow] using pow_le_pow_left' hbase 2
  have hMfinite : ∀ᵐ w ∂ν.prod μ, M w ≠ ∞ :=
    (ae_lt_top hM (by simpa only [one_mul] using hF (fun _ => 1) measurable_const hOne)).mono
      (fun _ h => h.ne)
  have hAM := integrable_toReal_of_lintegral_ne_top
    ((hA.ennreal_ofReal.comp measurable_fst).mul hM).aemeasurable (hF _ hA.ennreal_ofReal hA₂)
  have hAreal : Integrable (fun w : ℝ × Ω => A w.1 * A w.1) (ν.prod μ) := by
    have hAb : Integrable (fun t => A t * A t) ν := by
      have := integrable_toReal_of_lintegral_ne_top
        ((hA.ennreal_ofReal).pow_const (2 : ℝ)).aemeasurable
        (show (∫⁻ t, (ENNReal.ofReal (A t)) ^ (2 : ℝ) ∂ν) ≠ ∞ by
          simpa only [ENNReal.rpow_two] using hA₂)
      simpa only [ENNReal.rpow_two, pow_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hA₀ _)] using this
    exact hAb.comp_fst μ
  have hAMreal : Integrable (fun w : ℝ × Ω => A w.1 * (M w).toReal) (ν.prod μ) := by
    convert hAM using 1
    ext w
    simp only [Pi.mul_apply, Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hA₀ _)]
  refine ⟨?_, hMfinite⟩
  have h := ((hAMreal.const_mul (C * 4)).add (hAreal.const_mul L)).const_mul (4 * C * Real.exp R)
  convert h using 1
  ext w
  simp only [Pi.add_apply]
  ring

end LSV
