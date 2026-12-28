/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Disintegration of a relative density against bounded price tests. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {P γ : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure γ]
    {d f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}

/-- A density-weighted fiber integral represents all bounded tests of the first coordinate. -/
theorem integrable_and_integral_fst_mul_withDensity_prod_of_fiber
    (hd : Measurable d) (hd₀ : ∀ᵐ z ∂P.prod γ, 0 ≤ d z)
    (hf : Integrable f ((P.prod γ).withDensity (fun z => ENNReal.ofReal (d z))))
    (hg : ∀ᵐ x ∂P, (∫ y, f (x, y) * d (x, y) ∂γ) = g x) :
    Integrable g P ∧
      ∀ (φ : ℝ → ℝ) {B : ℝ}, Measurable φ → (∀ x, |φ x| ≤ B) →
        (∫ z, φ z.1 * f z ∂(P.prod γ).withDensity (fun z => ENNReal.ofReal (d z))) =
          ∫ x, φ x * g x ∂P := by
  have htop : ∀ᵐ z ∂P.prod γ, ENNReal.ofReal (d z) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hfd : Integrable (fun z => f z * d z) (P.prod γ) := by
    apply ((integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal htop).mp hf).congr
    filter_upwards [hd₀] with z hz
    rw [smul_eq_mul, ENNReal.toReal_ofReal hz, mul_comm]
  refine ⟨hfd.integral_prod_left.congr hg, ?_⟩
  intro φ B hφ hB
  have hi : Integrable (fun z => φ z.1 * (f z * d z)) (P.prod γ) := by
    apply hfd.bdd_mul (c := B) (hφ.comp measurable_fst).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).le.trans (hB z.1)
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal htop]
  calc
    _ = ∫ z, φ z.1 * (f z * d z) ∂P.prod γ := by
      apply integral_congr_ae
      filter_upwards [hd₀] with z hz
      rw [smul_eq_mul, ENNReal.toReal_ofReal hz, mul_comm, mul_assoc]
    _ = _ := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [integral_const_mul, hx]

/-- Integrating the density in the second coordinate gives the first marginal density. -/
theorem map_fst_withDensity_prod_of_fiber
    (hd₀ : ∀ᵐ z ∂P.prod γ, 0 ≤ d z) (hd : Integrable d (P.prod γ))
    (hg : ∀ᵐ x ∂P, (∫ y, d (x, y) ∂γ) = g x) :
    ((P.prod γ).withDensity (fun z => ENNReal.ofReal (d z))).map Prod.fst =
      P.withDensity (ENNReal.ofReal ∘ g) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← Set.prod_univ,
    setLIntegral_prod _ hd.aemeasurable.ennreal_ofReal.restrict, Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae hd.prod_right_ae,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hd₀)] with x hx hi hn
  rw [Function.comp_apply, ← hx, ofReal_integral_eq_lintegral_ofReal hi hn]

end DufetelleMath.MathematicalFinance
