/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalPositivePriceMarginal

/-! The selected joint density and its price marginal. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- The price density obtained by integrating the selected joint density
over the factor. -/
noncomputable def priceMarginalDensity (S : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (w : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (S.density (w.1,(w.2,y)))

theorem priceMarginalDensity_measurable : Measurable S.priceMarginalDensity := by
  have hm : Measurable (fun w : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (S.density (w.1.1,(w.1.2,w.2)))) :=
    (S.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).ennreal_ofReal
  exact hm.lintegral_prod_right' (ν := volume)

theorem priceMarginalDensity_represents_price :
    ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      (S.law t : Measure (ℝ × ℝ)).map Prod.fst =
        volume.withDensity (fun x => S.priceMarginalDensity (t,x)) := by
  have h := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self S.density_slices
  filter_upwards [h] with t ht
  ext J hJ
  rw [Measure.map_apply measurable_fst hJ, ht, withDensity_apply _ (measurable_fst hJ),
    withDensity_apply _ hJ]
  have hs : Prod.fst ⁻¹' J = J ×ˢ (univ : Set ℝ) := by ext w; simp
  rw [hs]
  change (∫⁻ z in J ×ˢ (univ : Set ℝ), ENNReal.ofReal (S.density (t,z))
      ∂((volume : Measure ℝ).prod volume)) = _
  rw [← Measure.restrict_prod_eq_prod_univ]
  have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (S.density (t,z))) :=
    (S.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  exact lintegral_prod _ hf.aemeasurable

/-- The selected price marginal has a uniform essential upper bound
on every positive-time strip, from the scalar Gaussian mixture for the
same marginal law. -/
theorem priceMarginalDensity_upper
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ᵐ t ∂volume.restrict (Ioc δ d.T), ∀ᵐ x ∂volume,
      S.priceMarginalDensity (t,x) ≤ c := by
  obtain ⟨P, _, _, _, _, _, _, hlim, _, rep, _, hmix, _, _, _, _, _, _⟩ :=
    d.scalarEuler_exists_positive_gaussian_density hT lam hlam μ₀ D DD K hK hDm hDDm hb hsec hc
  let Q := scalarPathMarginal d.T hT.le P
  let f := scalarParametrixInitialMixture rep.coefficient (Q 0)
  have hfm : Measurable f := hmix.1
  obtain ⟨_, _, B, V, _, _, hB, hV, hupper⟩ := hmix.2.2.2
  let c := B * gaussianHeatKernel (V * δ) 0
  have hcenter (t : ℝ) (ht : δ ≤ t) : gaussianHeatKernel (V * t) 0 ≤ gaussianHeatKernel (V * δ) 0 := by
    have h₀ : 0 < Real.sqrt (2 * Real.pi * (V * δ)) := by positivity
    have h₁ : Real.sqrt (2 * Real.pi * (V * δ)) ≤ Real.sqrt (2 * Real.pi * (V * t)) :=
      Real.sqrt_le_sqrt (by gcongr)
    simpa only [gaussianHeatKernel, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero,
      zero_div, Real.exp_zero, mul_one] using inv_anti₀ h₀ h₁
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, ?_⟩
  have hsub : Ioc δ d.T ⊆ Ioc (0 : ℝ) d.T := fun t ht => ⟨hδ.trans ht.1, ht.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (priceMarginalDensity_represents_price (S := S)),
    ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc δ d.T))] with t ht ht'
  have ht₀ := hsub ht'
  have hsame : volume.withDensity (fun x => ENNReal.ofReal (f (t,x))) =
      volume.withDensity (fun x => S.priceMarginalDensity (t,x)) := by
    calc
      _ = (Q t : Measure ℝ) := (hmix.2.2.1 t ht₀).2.2.2
      _ = (S.law t : Measure (ℝ × ℝ)).map Prod.fst := by
        rw [← ProbabilityMeasure.toMeasure_map]
        exact congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ))
          (S.price_marginal_of_scalar_limit _ hlim t ⟨ht₀.1.le, ht₀.2⟩).symm
      _ = _ := ht
  have hae := (withDensity_eq_iff_of_sigmaFinite
    ((hfm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable)
    ((priceMarginalDensity_measurable (S := S)).comp (measurable_const.prodMk measurable_id)).aemeasurable).mp hsame
  filter_upwards [hae] with x hx
  change ENNReal.ofReal (f (t,x)) = S.priceMarginalDensity (t,x) at hx
  rw [← hx]
  apply ENNReal.ofReal_le_ofReal
  have hi := gaussianHeatKernel_probability_integrable (Q 0) (V * t) x (mul_pos hV ht₀.1)
  have hlt : (∫ y, gaussianHeatKernel (V * t) (y - x) ∂(Q 0 : Measure ℝ)) ≤
      gaussianHeatKernel (V * δ) 0 := by
    have h := integral_mono hi (integrable_const (gaussianHeatKernel (V * δ) 0))
      (fun y => (gaussianHeatKernel_le_center _ _ (mul_pos hV ht₀.1)).trans (hcenter t ht'.1.le))
    simpa only [integral_const, probReal_univ, one_smul] using h
  exact ((hupper t ht₀ x).2).trans (mul_le_mul_of_nonneg_left hlt hB)

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
