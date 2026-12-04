import LSV.StrongExistence.RealConditionalMomentExtraction
import LSV.StrongExistence.ReciprocalStripEstimate
import LSV.StrongExistence.PeriodicPriceSourceFibre
import LSV.StrongExistence.PeriodicPriceSourcePrimitive

/-! Local mixed Sobolev closure for the moment of the real-profile weak
law, including the price-dependent variance contribution. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- Lemma 15.3 on compact price strips for the selected real-profile
law and its actual conditional moment. -/
theorem conditional_moment_reciprocal_strip_sobolev
    (H : WholeSpaceFluxCore S) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (β δ R : ℝ) (hβ : 1 < β) (hδ : 0 < δ) (hδT : δ < d.T) (hR : 0 < R) :
    let κ := volume.restrict (Ioc δ d.T)
    let ξ := volume.restrict (Ioc (-R) R)
    let s := 2*β/(1+β)
    let M₀ := d.wholeSpaceConditionalMoment S.density
    ∃ (f g : ℝ × ℝ → ℝ) (C : ℝ≥0∞), Measurable f ∧ Measurable g ∧ C < ⊤ ∧
      (∀ᵐ t ∂κ, AbsolutelyContinuousOnInterval (fun x => f (t,x)) (-R) R ∧
        (fun x => (Real.sqrt (M₀ (t,x)))⁻¹) =ᵐ[volume.restrict (Icc (-R) R)] (fun x => f (t,x)) ∧
        (fun x => g (t,x)) =ᵐ[ξ] deriv (fun x => f (t,x))) ∧
      (∀ᵐ t ∂κ, (∫⁻ x, ENNReal.ofReal |f (t,x)|^s ∂ξ) ≤ C) ∧
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal |g (t,x)|^s ∂ξ)^(2/s) ∂κ) < ⊤ := by
  intro κ ξ s M₀
  obtain ⟨sel,c,J,B,_,hc₀,_,hB,hdata,hlim⟩ :=
    exists_conditional_moment_strip_extraction H hlampos hi₀ h D DD K hK hD hDD hb hsec hc
      β δ R hβ hδ hδT hR.le
  let k := S.subsequence ∘ sel
  let E := d.periodicEntropyFamily hT lam hlam μ₀
  let g := fun i => d.classicalScalarCurve hT (k i) lam hlam μ₀
  let L := fun i => E.limit (k i)
  let a := fun i => driftTorusRadius (k i)
  let p := fun i => d.periodicEntropyFamilyDensity hT lam hlam μ₀ (k i)
  let V := fun i => originalVarianceApproximation d.T (k i) d.ell
  let shift := fun i (w : ℝ × ℝ) => (w.1,w.2+a i)
  let M := fun i w => (g i).limitConditionalMoment (L i).density (shift i w)
  let src := fun i w => (E.systems (k i)).limitCovarianceMeanField (L i) (shift i w)
  let P := fun i w => ENNReal.ofReal ((E.systems (k i)).reciprocalPriceSourceFibre (L i) (shift i w))
  let hg := fun i => d.classicalScalarCurve_profile hT (k i) lam hlam μ₀
  have ha (i : ℕ) : R+1 ≤ a i := (hdata i).1
  let price := fun i w => ENNReal.ofReal ((g i).q (shift i w))
  have hcertificate (i : ℕ) : Nonempty (ReciprocalStripInputs κ (-(R+1)) (-R) R
      (R+1) β (M i) (src i) (price i) (ENNReal.ofReal c) B (ENNReal.ofReal (J/d.amin))) :=
    d.periodic_reciprocal_strip_inputs hT lam hlam μ₀ (k i) δ R β hδ hδT.le
      hR.le hβ (ha i) c J B (hdata i).2.2.2 (hdata i).2.2.1 (hdata i).2.1
      (src i) (ae_of_all _ (fun _ => ae_of_all _ (fun _ => rfl)))
  let e := fun i => (hcertificate i).some
  have hκ : κ ≤ activeTimeMeasure d.T :=
    Measure.restrict_mono (Ioc_subset_Ioc_left hδ.le) le_rfl
  have htime : Ioc δ d.T ⊆ Icc 0 d.T :=
    fun _ hx => ⟨(hδ.trans hx.1).le,hx.2⟩
  have hκ' : κ ≤ compactTimeMeasure d.T := Measure.restrict_mono htime le_rfl
  have hκ₀ : activeTimeMeasure d.T ≤ compactTimeMeasure d.T :=
    Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have hshift (i : ℕ) : Measurable (shift i) :=
    measurable_fst.prodMk (measurable_snd.add_const (a i))
  have hM (i : ℕ) : Measurable (M i) :=
    (((E.systems (k i)).limitConditionalMoment_measurable (hg i) (L i))).comp (hshift i)
  have hsrc (i : ℕ) : Measurable (src i) :=
    (((E.systems (k i)).limitCovarianceMeanField_borel (L i) (hg i))).comp (hshift i)
  have hP (i : ℕ) : Measurable (P i) :=
    ((((E.systems (k i)).reciprocalPriceSourceFibre_measurable (L i) (hg i))).comp (hshift i)).ennreal_ofReal
  have heq (i : ℕ) : ∀ᵐ t ∂κ, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      M i (t,x) = wholeSpaceFactorIntegral (fun w => V i w*p i w) (t,x) /
        wholeSpaceFactorIntegral (p i) (t,x) := by
    have he := (d.periodicEntropyFamily_centered_moment_eq hT lam hlam μ₀ (k i)).filter_mono (ae_mono hκ)
    filter_upwards [he] with t ht
    exact ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (by linarith [ha i]) (by linarith [ha i])) ht
  have hconv : ∀ᵐ t ∂κ, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      Tendsto (fun i => M i (t,x)) atTop (𝓝 (M₀ (t,x))) := by
    filter_upwards [(Measure.ae_ae_of_ae_prod hlim).filter_mono (ae_mono hκ'),
      ae_all_iff.mpr heq] with t ht₁ ht₂
    filter_upwards [ht₁.filter_mono (ae_mono Measure.restrict_le_self), ae_all_iff.mpr ht₂] with x hx he
    exact hx.congr' (Eventually.of_forall (fun i => (he i).symm))
  let Q := fun i t => ξ.withDensity (fun x => price i (t,x))
  have hLx (i : ℕ) : (g i).initial.Lx=2*a i := rfl
  have hfibre (i : ℕ) : ∀ᵐ t ∂κ, ∀ᵐ x ∂Q i t,
      (ENNReal.ofReal |src i (t,x)/Real.sqrt (M i (t,x))|)^2 ≤ P i (t,x) := by
    have hF := ((E.systems (k i)).reciprocalPriceSourceFibre_bounds (L i) (hg i)).filter_mono (ae_mono hκ)
    filter_upwards [hF] with t ht
    have ht' := ae_add_right_restrict_of_cell
      (l := -R) (r := R) (a := a i) (L := (g i).initial.Lx)
      (by linarith [ha i]) (by linarith [ha i,hLx i]) ht
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ht'] with x hx
    dsimp only [src,M,P,shift]
    rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
    exact ENNReal.ofReal_le_ofReal hx.2.2.2.1
  obtain ⟨B₀,C₀,_,_,hp₀⟩ := d.periodicEntropyFamily_price_source_primitive_timewise hT lam hlampos μ₀ hi₀ h
  let C₁ := ENNReal.ofReal B₀^(1/2 : ℝ)*ENNReal.ofReal C₀^(1/2 : ℝ)
  let C₂ := C₁*κ univ
  have hC₁ : C₁ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hC₂ : C₂ < ⊤ := ENNReal.mul_lt_top hC₁ (measure_lt_top _ _)
  have hpBudget (i : ℕ) : (∫⁻ t, (∫⁻ x, P i (t,x) ∂Q i t) ∂κ) ≤ C₂ := by
    have hh := ((E.systems (k i)).reciprocalPriceSourceFibre_periodic_budget (L i) (hg i)
      (ENNReal.ofReal B₀) (ENNReal.ofReal C₀) ?_).filter_mono (ae_mono hκ)
    · refine (lintegral_mono_ae ?_).trans_eq (lintegral_const C₁)
      filter_upwards [hh] with t ht
      have hqt : Measurable (fun x => ENNReal.ofReal ((g i).q (t,x))) :=
        ((g i).continuous_q.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      have hPt : Measurable (fun x => ENNReal.ofReal ((E.systems (k i)).reciprocalPriceSourceFibre (L i) (t,x))) :=
        ((((E.systems (k i)).reciprocalPriceSourceFibre_measurable (L i) (hg i))).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal
      change (∫⁻ x, P i (t,x) ∂ξ.withDensity (fun x => ENNReal.ofReal ((g i).q (t,x+a i)))) ≤ C₁
      exact (lintegral_add_right_withDensity_le_cell
        (by linarith [ha i]) (by linarith [ha i,hLx i]) _ _ hPt hqt).trans ht
    · have hp := Measure.ae_ae_of_ae_prod ((E.systems (k i)).actual_density_active_rect_L1 (L i)).2.1
      filter_upwards [(hp₀ (k i)).filter_mono (ae_mono hκ₀),hp] with t ht hp
      let ν := rectangleMeasure (g i).initial.Lx (g i).initial.Ly
      change Integrable (fun z => (L i).density (t,z)*((g i).timeV (t,z))⁻¹^4) ν ∧
        (∫ z, (L i).density (t,z)*((g i).timeV (t,z))⁻¹^4 ∂ν) ≤ B₀ ∧
        Integrable (fun z => (L i).density (t,z)*(g i).timeV (t,z)^2*(g i).timeLogX (t,z)^4) ν ∧
        (∫ z, (L i).density (t,z)*(g i).timeV (t,z)^2*(g i).timeLogX (t,z)^4 ∂ν) ≤ C₀ at ht
      change Integrable (fun z => ((g i).timeV (t,z))⁻¹^4*(L i).density (t,z)) ν ∧
        (∫⁻ z, ENNReal.ofReal (((g i).timeV (t,z))⁻¹^4*(L i).density (t,z)) ∂ν) ≤ ENNReal.ofReal B₀ ∧
        Integrable (fun z => (g i).timeV (t,z)^2*(g i).timeLogX (t,z)^4*(L i).density (t,z)) ν ∧
        (∫⁻ z, ENNReal.ofReal ((g i).timeV (t,z)^2*(g i).timeLogX (t,z)^4*(L i).density (t,z)) ∂ν) ≤ ENNReal.ofReal C₀
      have hI : (fun z => ((g i).timeV (t,z))⁻¹^4*(L i).density (t,z)) =
          fun z => (L i).density (t,z)*((g i).timeV (t,z))⁻¹^4 := by funext z; ring
      have hC : (fun z => (g i).timeV (t,z)^2*(g i).timeLogX (t,z)^4*(L i).density (t,z)) =
          fun z => (L i).density (t,z)*(g i).timeV (t,z)^2*(g i).timeLogX (t,z)^4 := by funext z; ring
      rw [hI,hC]
      simp_rw [congrFun hI,congrFun hC]
      rw [← ofReal_integral_eq_lintegral_ofReal ht.1
        (hp.mono (fun z hz => mul_nonneg hz (pow_nonneg (inv_nonneg.mpr (((g i).coeff t).pV z).le) _))),
        ← ofReal_integral_eq_lintegral_ofReal ht.2.2.1
        (hp.mono (fun z hz => mul_nonneg (mul_nonneg hz (sq_nonneg _)) (by positivity)))]
      exact ⟨ht.1,ENNReal.ofReal_le_ofReal ht.2.1,ht.2.2.1,ENNReal.ofReal_le_ofReal ht.2.2.2⟩
  let C := (ENNReal.ofReal c)⁻¹*(1+B)
  have hc' : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc₀
  have hC : C < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hc')
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,lt_top_iff_ne_top.mpr hB⟩)
  have hM₀ : Measurable M₀ := by
    let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
    exact Calibration.completedConditionalMoment_measurable (ν := volume)
      (S.density ∘ e) (fun w : (ℝ × ℝ) × ℝ => Real.exp (d.ell (e w)))
      (S.measurable.comp e.measurable) (d.ell_measurable.exp.comp e.measurable)
  obtain ⟨u,v,hu,hv,hac,hbound,henergy⟩ :=
    conditional_moment_sobolev_of_local_fibre_bounds κ
      (show -(R+1) < -R by linarith) (show -R < R by linarith) (show R < R+1 by linarith) hβ
      M (fun i => (e i).slope) src M₀ hM (fun i => (e i).slope_measurable) hsrc hM₀
      (ae_all_iff.mpr (fun i => (e i).weak)) (ae_all_iff.mpr (fun i => (e i).positive))
      (ae_of_all _ (fun t => ae_of_all _ (fun x => Calibration.completedConditionalMoment_positive _ _ (t,x)))) hconv
      price (fun i => (e i).energy) (fun i => (e i).inverse) P
      (fun i => (e i).price_measurable) (fun i => (e i).energy_measurable)
      (fun i => (e i).inverse_measurable) hP
      (ENNReal.ofReal c) (ENNReal.ofReal (J/d.amin)) B C₂
      hc'.ne' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hB hC₂.ne
      (fun i => (e i).lower) (fun i => (e i).mass) (fun i => (e i).centered)
      hfibre (fun i => (e i).amplitude) (fun i => (e i).centered_budget) (fun i => (e i).inverse_budget) hpBudget
  exact ⟨u,v,C,hu,hv,hC,hac,hbound,henergy⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
