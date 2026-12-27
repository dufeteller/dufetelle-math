/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.RootSmoothing
import LSV.Calibration.FluxEstimates.SmoothingRepresentatives
import LSV.MainTheorems.CalibratedWeakExistence

open MeasureTheory Set Filter
open scoped ENNReal

namespace LSV.FluxEstimates

noncomputable section

private abbrev E := ℝ × (ℝ × ℝ)
private abbrev plane : Measure (ℝ × ℝ) := volume.prod volume
private abbrev window (δ T : ℝ) : Measure E := (volume.restrict (Ioo δ T)).prod plane

/-- The estimate and the weak derivative certificates on the same density. -/
def HasPriceSmoothingEstimate (δ T : ℝ) (p : E → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  let μ := window δ T
  ∃ Dp Dw : E → ℝ,
    Integrable Dp μ ∧ Integrable Dw μ ∧
    HasWindowWeakPriceDerivative (Ioo δ T) p Dp ∧
    HasWindowWeakPriceDerivative (Ioo δ T) (fun u : E => v (u.1,u.2.2) * p u) Dw ∧
    ∀ β : ℝ, 0 < β →
      Integrable (fun u : E => v (u.1,u.2.2) ^ (-β) * p u) μ ∧
      ∀ (K : ℝ → ℝ) (h : ℝ), 0 < h → (∀ᵐ z ∂volume, 0 ≤ K z) →
        Integrable K volume → (∫ z, K z) = 1 → Integrable (fun z => K z * |z|) volume →
        let p_h := priceKernelSmooth K h p
        let m₁ := ∫ z, K z * |z|
        (∀ᵐ t ∂volume.restrict (Ioo δ T), (∫ z, p_h (t,z) ∂plane) = 1) ∧
        Integrable (fun u => smoothingCalibratedFlux p_h v u -
          smoothingCalibratedFlux p v u) μ ∧
        (∫ u, |smoothingCalibratedFlux p_h v u - smoothingCalibratedFlux p v u| ∂μ) ≤
          h * m₁ * (∫ u, |Dp u| ∂μ) +
          2 * (∫ u : E, v (u.1,u.2.2) ^ (-β) * p u ∂μ) ^ (1 / (1 + β)) *
            (h * m₁ * ∫ u, |Dw u| ∂μ) ^ (β / (1 + β))

private theorem moment_of_nat_moment {μ : Measure E} (p f : E → ℝ) (hp : Integrable p μ)
    (hp0 : ∀ u, 0 ≤ p u) (hf : Measurable f) (hf0 : ∀ u, 0 ≤ f u) (s : ℝ)
    (hs : 0 ≤ s) (hA : Integrable (fun u => (f u) ^ (⌈s⌉₊ : ℕ) * p u) μ) :
    Integrable (fun u => f u ^ s * p u) μ := by
  apply (hp.add hA).mono' ((hf.pow_const _).aestronglyMeasurable.mul hp.aestronglyMeasurable)
  apply ae_of_all
  intro u
  change ‖f u ^ s * p u‖ ≤ p u + f u ^ (⌈s⌉₊ : ℕ) * p u
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf0 u) _) (hp0 u))]
  by_cases hu : f u ≤ 1
  · have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_one (hf0 u) hu hs) (hp0 u)
    linarith [mul_nonneg (pow_nonneg (hf0 u) (⌈s⌉₊ : ℕ)) (hp0 u)]
  · have hh := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu) (Nat.le_ceil s)) (hp0 u)
    rw [Real.rpow_natCast] at hh
    linarith [hp0 u]

open LSV

/-- In the factor-only case, the smoothing quotient uses the very same
completion as the original calibrated stochastic equation. -/
theorem smoothingConditionalMoment_eq_original (d : OriginalLSVCoefficientValues)
    (p : E → ℝ) (hp0 : ∀ u, 0 ≤ p u) (v : ℝ × ℝ → ℝ)
    (hv : ∀ u : E, Real.exp (d.ell u) = v (u.1,u.2.2)) (tx : ℝ × ℝ) :
    smoothingConditionalMoment p v tx = d.wholeSpaceConditionalMoment p tx := by
  let q := ∫ y, p (tx.1,(tx.2,y))
  let A := ∫ y, v (tx.1,y) * p (tx.1,(tx.2,y))
  have hq : 0 ≤ q := integral_nonneg (fun _ => hp0 _)
  have he : (∫ y, Real.exp (d.ell (tx.1,(tx.2,y))) * p (tx.1,(tx.2,y))) = A := by
    apply integral_congr_ae
    exact ae_of_all _ (fun y => congrArg (fun z => z * p (tx.1,(tx.2,y))) (hv (tx.1,(tx.2,y))))
  unfold smoothingConditionalMoment OriginalLSVCoefficientValues.wholeSpaceConditionalMoment
    Calibration.completedConditionalMoment Calibration.conditionalMoment Calibration.moment
  dsimp only
  rw [he]
  change (if 0 < q ∧ 0 < A then A / q else 1) = if 0 < A / q then A / q else 1
  have hc : (0 < q ∧ 0 < A) ↔ 0 < A / q := by
    rw [div_pos_iff]
    exact ⟨fun h => Or.inl ⟨h.2,h.1⟩,
      fun h => h.elim (fun h => ⟨h.2,h.1⟩) (fun h => (not_lt_of_ge hq h.2).elim)⟩
  by_cases h : 0 < A / q
  · simp only [hc.mpr h, h, and_self, ite_true]
  · have hh : ¬ (0 < q ∧ 0 < A) := fun ha => h (hc.mp ha)
    simp only [hh, h, ite_false]

/-- Every constructed real-factor G0 density with factor-only variance
satisfies the convolution estimate. The moments are recovered from its own
approximating sequence and the derivatives from its own Sobolev regularity. -/
theorem wholeSpaceDensityCurve_priceSmoothing
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} (hlam : 0 < lam)
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀) (hroot : WholeSpaceRootRegularity d.T C.density)
    (hfactor : ∀ t x y : ℝ, d.ell (t,(x,y)) = d.ell (t,(0,y)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < d.T) :
    HasPriceSmoothingEstimate δ d.T C.density (fun b => Real.exp (d.ell (b.1,(0,b.2)))) := by
  let p := C.density
  let v : ℝ × ℝ → ℝ := fun b => Real.exp (d.ell (b.1,(0,b.2)))
  let κ : Measure ℝ := volume.restrict (Ioo δ d.T)
  let μ := window δ d.T
  let vE := fun u : E => v (u.1,u.2.2)
  have hv : ∀ u : E, Real.exp (d.ell u) = vE u := fun u => congrArg Real.exp (hfactor _ _ _)
  have hvm : Measurable v := d.ell_measurable.exp.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hv0 (b : ℝ × ℝ) : 0 < v b := Real.exp_pos _
  have hκ : κ ≤ compactTimeMeasure d.T :=
    Measure.restrict_mono (show Ioo δ d.T ⊆ Icc 0 d.T from fun _ hu => ⟨hδ.le.trans hu.1.le, hu.2.le⟩) le_rfl
  have hμ : μ ≤ (compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono hκ le_rfl
  have hclosed : κ ≤ volume.restrict (Icc δ d.T) := Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have hμclosed : μ ≤ (volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono hclosed le_rfl
  have hp := C.integrable.mono_measure hμ
  have hm : ∀ᵐ t ∂κ, (∫ z, p (t,z) ∂(volume : Measure (ℝ × ℝ))) = 1 :=
    ae_mono hκ C.unit_slices
  have hpMass : ∀ᵐ t ∂κ, (∫ z, p (t,z) ∂plane) = 1 := by
    simpa only [Measure.volume_eq_prod] using hm
  obtain ⟨Dx, _, _, _, _, _, _, hr⟩ := hroot δ hδ hδT
  let r : ℝ := 3/2
  have hr1 : 1 < r := by norm_num [r]
  have hr2 : r < 2 := by norm_num [r]
  have hs : Real.conjExponent r = 3 := by norm_num [r, Real.conjExponent]
  obtain ⟨hpr,hG,_,hWG⟩ := hr r hr1 hr2
  let G := fun u : E => rootGradient (1/r) (p u) (Dx u)
  have hP : Integrable (fun u : E => vE u ^ Real.conjExponent r * p u) μ := by
    rw [hs]
    have hi := (d.periodicEntropyFamily_weighted_products_tendsto
      hT lam hlam μ₀ hi₀ C.subsequence C.strictMono p C.integrable C.strong_density 0 3).1
    have hj := hi.mono_measure hμ
    apply hj.congr
    apply ae_of_all
    intro u
    change Real.exp (d.ell u) ^ (3 : ℕ) * p u = vE u ^ (3 : ℝ) * p u
    rw [hv]
    congr 1
    exact (Real.rpow_natCast (vE u) 3).symm
  have hWG' : ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => p (t,z) ^ (1/r))
      (fun z => G (t,z)) (1,0) := (show ∀ᵐ t ∂κ, _ from ae_mono hclosed hWG).mono
        (fun _ ht => ht.1)
  let Dp := fun u : E => r * (p u ^ (1/r)) ^ (r-1) * G u
  let Dw := fun u : E => vE u * Dp u
  obtain ⟨hDp,hDw,hpW,hwW⟩ := smoothing_derivatives_of_root δ d.T p G v C.measurable
    C.nonnegative hvm hv0 r hr1 hp (hpr.mono_measure hμclosed) (hG.mono_measure hμclosed)
    hWG' hP
  refine ⟨Dp,Dw,hDp,hDw,hpW,hwW,?_⟩
  intro β hβ
  have hV : Measurable vE := hvm.comp (measurable_fst.prodMk measurable_snd.snd)
  have hI := (d.periodicEntropyFamily_weighted_products_tendsto
    hT lam hlam μ₀ hi₀ C.subsequence C.strictMono p C.integrable C.strong_density 1 (⌈β⌉₊ : ℕ)).1
  have hI' : Integrable (fun u : E => (vE u)⁻¹ ^ (⌈β⌉₊ : ℕ) * p u) μ := by
    apply (hI.mono_measure hμ).congr
    exact ae_of_all _ fun u => by change ((Real.exp (d.ell u))⁻¹) ^ (⌈β⌉₊ : ℕ) * p u = _; rw [hv]
  have hB : Integrable (fun u : E => vE u ^ (-β) * p u) μ := by
    have hi := moment_of_nat_moment p (fun u => (vE u)⁻¹) hp C.nonnegative hV.inv
      (fun u => inv_nonneg.mpr (hv0 (u.1,u.2.2)).le) β hβ.le hI'
    apply hi.congr
    exact ae_of_all _ fun u => by
      change (vE u)⁻¹ ^ β * p u = vE u ^ (-β) * p u
      rw [Real.inv_rpow (hv0 (u.1,u.2.2)).le, Real.rpow_neg (hv0 (u.1,u.2.2)).le]
  refine ⟨hB,?_⟩
  intro K h hh hK0 hKi hKmass hKfirst
  exact calibrated_priceKernelSmooth_L1_ae δ d.T p Dp Dw v K h β hh hβ
    C.measurable.aemeasurable (ae_of_all _ C.nonnegative) hvm.aemeasurable
    (ae_of_all _ hv0) hpMass hDp hDw hpW hwW hB hK0 hKi hKmass hKfirst

/-- Existence and the smoothing estimate refer to the same occupation
density of the same original calibrated solution. -/
theorem calibrated_weak_existence_with_priceSmoothing
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hp₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x)))
    (hfactor : ∀ t x y : ℝ, d.ell (t,(x,y)) = d.ell (t,(0,y))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes C,
      ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity ∧
        ∀ δ : ℝ, 0 < δ → δ < d.T →
          HasPriceSmoothingEstimate δ d.T C.density (fun b => Real.exp (d.ell (b.1,(0,b.2)))) := by
  obtain ⟨C,H,S,hS,hq⟩ :=
    d.calibrated_weak_existence hT lam hlam μ₀ hi₀ hp₀ h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,H,S,hS,hq,wholeSpaceDensityCurve_priceSmoothing hlam hi₀ C hS.1 hfactor⟩

end

end LSV.FluxEstimates
