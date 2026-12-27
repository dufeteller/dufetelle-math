/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CenteredPeriodicMomentIdentity
import LSV.StrongExistence.CenteredPeriodicInverseBudget
import LSV.StrongExistence.PeriodicReciprocalMomentFields

/-! Centered and inverse-moment strip estimates on the actual periodic
approximations of both profiles. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace LSV

/-- The data used in the Sobolev closure for one actual periodic
approximation, in centered coordinates. -/
structure ReciprocalStripInputs
    (κ : Measure ℝ) (l a b r β : ℝ) (M source : ℝ × ℝ → ℝ) (price : ℝ × ℝ → ℝ≥0∞) (c B H : ℝ≥0∞) where
  slope : ℝ × ℝ → ℝ
  inverse : ℝ × ℝ → ℝ≥0∞
  energy : ℝ × ℝ → ℝ≥0∞
  slope_measurable : Measurable slope
  price_measurable : Measurable price
  inverse_measurable : Measurable inverse
  energy_measurable : Measurable energy
  weak : ∀ᵐ t ∂κ, HasWeakScalarDerivativeOnInterval (fun x => M (t,x))
    (fun x => M (t,x)*(slope (t,x)+source (t,x))) l r
  positive : ∀ᵐ t ∂κ, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M (t,x)
  lower : ∀ᵐ t ∂κ, ∀ᵐ x ∂volume.restrict (Ioc a b), c ≤ price (t,x)
  mass : ∀ᵐ t ∂κ, ((volume.restrict (Ioc a b)).withDensity (fun x => price (t,x))) univ ≤ 1
  centered : ∀ᵐ t ∂κ, ∀ᵐ x ∂(volume.restrict (Ioc a b)).withDensity (fun x => price (t,x)),
    ENNReal.ofReal |slope (t,x)/Real.sqrt (M (t,x))| ≤
      energy (t,x) ^ (1/2 : ℝ)*inverse (t,x) ^ (1/2 : ℝ)
  amplitude : ∀ᵐ t ∂κ, ∀ᵐ x ∂(volume.restrict (Ioc a b)).withDensity (fun x => price (t,x)),
    (ENNReal.ofReal |(Real.sqrt (M (t,x)))⁻¹|)^2 ≤ inverse (t,x)
  centered_budget : (∫⁻ t, (∫⁻ x, energy (t,x) ∂
      (volume.restrict (Ioc a b)).withDensity (fun x => price (t,x))) ∂κ) ≤ H
  inverse_budget : ∀ᵐ t ∂κ, (∫⁻ x, inverse (t,x)^β ∂
    (volume.restrict (Ioc a b)).withDensity (fun x => price (t,x))) ≤ B

/-- The actual selected density supplies the common strip inputs.
The separate price source can be computed on the same cell or replaced
by an almost-everywhere equal representative on the larger interval. -/
theorem OriginalLSVCoefficientValues.periodic_reciprocal_strip_inputs
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ : ProbabilityMeasure (ℝ × ℝ)) (k : ℕ)
    (δ R β : ℝ) (hδ : 0 < δ) (hδT : δ ≤ d.T) (hR : 0 ≤ R) (hβ : 1 < β)
    (haR : R+1 ≤ driftTorusRadius k)
    (c H : ℝ) (B : ℝ≥0∞)
    (hLower : ∀ᵐ t ∂volume.restrict (Ioc δ d.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      c ≤ wholeSpaceFactorIntegral (d.periodicEntropyFamilyDensity hT lam hlam μ k) (t,x))
    (hInv : ∀ᵐ t ∂compactTimeMeasure d.T,
      let p := d.periodicEntropyFamilyDensity hT lam hlam μ k
      let V := originalVarianceApproximation d.T k d.ell
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (p (t,z))*ENNReal.ofReal |(V (t,z))⁻¹|^β) ≤ B)
    (hEnergy : (∫ t in δ..d.T, ((d.periodicEntropyFamily hT lam hlam μ).dissipation k).timeEnergy t) ≤ H) :
    let E := d.periodicEntropyFamily hT lam hlam μ
    let g := d.classicalScalarCurve hT k lam hlam μ
    let L := E.limit k
    let a := driftTorusRadius k
    let M := fun w : ℝ × ℝ => g.limitConditionalMoment L.density (w.1,w.2+a)
    ∀ source : ℝ × ℝ → ℝ,
      (∀ᵐ t ∂volume.restrict (Ioc δ d.T), ∀ᵐ x ∂volume.restrict (Ioo (-(R+1)) (R+1)),
        source (t,x) = (E.systems k).limitCovarianceMeanField L (t,x+a)) →
      Nonempty (ReciprocalStripInputs (volume.restrict (Ioc δ d.T)) (-(R+1)) (-R) R (R+1)
        β M source (fun w => ENNReal.ofReal (g.q (w.1,w.2+a))) (ENNReal.ofReal c) B (ENNReal.ofReal (H/d.amin))) := by
  intro E g L a M source hSource
  let S := E.systems k
  let κ := volume.restrict (Ioc δ d.T)
  let ξ := volume.restrict (Icc 0 g.initial.Lx)
  let shift := fun w : ℝ × ℝ => (w.1,w.2+a)
  have hSm : Measurable shift := measurable_fst.prodMk (measurable_snd.add_const a)
  have hκ : κ ≤ activeTimeMeasure d.T :=
    Measure.restrict_mono (Ioc_subset_Ioc_left hδ.le) le_rfl
  have htime : Ioc δ d.T ⊆ Icc 0 d.T :=
    fun _ hx => ⟨(hδ.trans hx.1).le,hx.2⟩
  have hκ' : κ ≤ compactTimeMeasure d.T := Measure.restrict_mono htime le_rfl
  have ha : g.initial.Lx/2=a := by change 2*a/2=a; ring
  have hcellL : 0 ≤ -R+a := by linarith
  have hcellR : R+a ≤ g.initial.Lx := by linarith
  have hg := d.classicalScalarCurve_profile hT k lam hlam μ
  obtain ⟨B',hBm,hw,hz,_⟩ := (E.weakGradientFamily.weak_price k).measurable_zero_representative
    (Lp.stronglyMeasurable L.density).measurable (E.weakGradientFamily.zero_price k)
  let slope := fun w => S.rawPriceDerivativeMean L B' (shift w)-g.qx (shift w)/g.q (shift w)
  let price := fun w => ENNReal.ofReal (g.q (shift w))
  let inv := fun w => ENNReal.ofReal (S.reciprocalVarianceFibre L (shift w))
  let en := fun w => ENNReal.ofReal (S.reciprocalCenteredEnergyFibre L B' (shift w))
  have hma (t : ℝ) (ht : t ∈ Icc 0 g.T) (x : ℝ) : d.amin ≤ g.a (t,x) := by
    have hh := (d.scalarWeakInput_identification hT k lam hlam μ).1
    change g.a = _ at hh
    rw [hh]
    exact (joinedCoefficientApproximation_bounds k (extendedFactorDiffusion d.T d.amin d.a)
      (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable) d.amin d.amax d.amin
      ⟨le_rfl,d.amin_le_amax⟩
      (local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds)
      t (x-driftTorusRadius k)).1
  have hm := (g.continuous_q.measurable.comp hSm).ennreal_ofReal
  have hnm := ((S.reciprocalVarianceFibre_measurable L hg).comp hSm).ennreal_ofReal
  have hem := ((S.reciprocalCenteredEnergyFibre_measurable L hg B' hBm).comp hSm).ennreal_ofReal
  have hs := ((S.rawPriceDerivativeMean_measurable L hg B' hBm).comp hSm).sub
    ((g.continuous_qx.measurable.comp hSm).div (g.continuous_q.measurable.comp hSm))
  have htκ := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := δ) (b := d.T))
  refine ⟨⟨slope,inv,en,hs,hm,hnm,hem,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have hh := S.actual_conditional_moment_periodic_centered hg L B' hw
    filter_upwards [hh.filter_mono (ae_mono hκ),hSource] with t hh hsr
    refine (hh.on_shifted_interval (a := a) (l := -(R+1)) (r := R+1)
      (by linarith) (by linarith)).congr Filter.EventuallyEq.rfl ?_
    filter_upwards [hsr] with x hx
    dsimp only [slope,M,shift]
    rw [hx]
  · have hh := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
    filter_upwards [((Measure.ae_ae_of_ae_prod hh).filter_mono (ae_mono hκ))] with t ht
    exact ae_add_right_restrict_of_cell hcellL hcellR ht
  · have he := S.centeredDensity_price_marginal L
    have he' : wholeSpaceFactorIntegral (d.periodicEntropyFamilyDensity hT lam hlam μ k) =ᵐ[(activeTimeMeasure d.T).prod (volume.restrict (Icc (-a) a))]
        (fun z => g.q (shift z)) := by
      have hna : -g.initial.Lx/2 = -a := by rw [neg_div,ha]
      change _ =ᵐ[(activeTimeMeasure d.T).prod (volume.restrict (Icc (-g.initial.Lx/2) (g.initial.Lx/2)))]
        (fun z => g.q (z.1,z.2+g.initial.Lx/2)) at he
      rwa [hna,ha] at he
    have hsub : Ioc (-R) R ⊆ Icc (-a) a := fun x hx => ⟨by linarith [hx.1],hx.2.trans (by linarith)⟩
    filter_upwards [hLower,(Measure.ae_ae_of_ae_prod he').filter_mono (ae_mono hκ)] with t h₁ h₂
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h₁,
      ae_restrict_of_ae_restrict_of_subset hsub h₂] with x h₁ h₂
    exact ENNReal.ofReal_le_ofReal (h₁.trans_eq h₂)
  · filter_upwards [htκ] with t ht
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hqt : Measurable (fun x => ENNReal.ofReal (g.q (t,x))) :=
      (g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    change (∫⁻ x in Ioc (-R) R, ENNReal.ofReal (g.q (t,x+a))) ≤ 1
    refine (lintegral_add_right_restrict_le_cell hcellL hcellR _ hqt).trans ?_
    have hi : IntegrableOn (fun x => g.q (t,x)) (Icc 0 g.initial.Lx) :=
      (g.continuous_q.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (fun x => (g.positive_q t (htime ht) x).le)),
      g.mass_q t (htime ht),ENNReal.ofReal_one]
  · have hhh := (E.dissipation k).actual_reciprocal_centered_fibre hg B' hw hz d.amin d.amin_pos hma
    have hp0 := (S.actual_density_active_rect_L1 L).2.1
    filter_upwards [hhh.filter_mono (ae_mono hκ),htκ,
      (Measure.ae_ae_of_ae_prod hp0).filter_mono (ae_mono hκ),
      (S.actualPriceWeight_positive hg L).filter_mono (ae_mono hκ)] with t hh ht hp0 hw₀
    have hpos : ∀ᵐ x ∂ξ, 0 ≤ S.reciprocalVarianceFibre L (t,x) ∧
        0 ≤ S.reciprocalCenteredEnergyFibre L B' (t,x) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hw₀] with x hp0 hw₀
      have hq := (g.positive_q t ⟨(hδ.trans ht.1).le,ht.2⟩ x).le
      refine ⟨div_nonneg (integral_nonneg_of_ae (hp0.mono (fun y hy =>
        mul_nonneg (inv_nonneg.mpr ((g.coeff t).pV (x,y)).le) hy))) hq,
        div_nonneg (integral_nonneg_of_ae ?_) hq⟩
      filter_upwards [hp0,hw₀] with y hy hy'
      exact mul_nonneg (mul_nonneg hy hy'.le) (sq_nonneg _)
    have hC := ae_add_right_restrict_of_cell hcellL hcellR (hh.and hpos)
    have hC := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hC
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hC] with x ⟨hC,hN,hE⟩
    exact ofReal_abs_le_rpow_half_product hE hN (hC.trans_eq (mul_comm _ _))
  · have hh := (S.reciprocalVarianceFibre_amplitude L hg).filter_mono (ae_mono hκ)
    filter_upwards [hh] with t ht
    have hC := ae_add_right_restrict_of_cell hcellL hcellR ht
    have hC := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hC
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hC] with x hx
    change (ENNReal.ofReal |(Real.sqrt (g.limitConditionalMoment L.density (t,x+a)))⁻¹|)^2 ≤
      ENNReal.ofReal (S.reciprocalVarianceFibre L (t,x+a))
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hx
  · refine (lintegral_mono (fun t => lintegral_add_right_withDensity_le_cell hcellL hcellR _ _
      (((S.reciprocalCenteredEnergyFibre_measurable L hg B' hBm).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal)
      ((g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal))).trans ?_
    exact ((E.dissipation k).reciprocalCenteredEnergyFibre_periodic_budget hg B' hBm hw hz
      d.amin d.amin_pos hma δ hδ hδT).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hEnergy d.amin_pos.le))
  · have hNb := (S.reciprocalVarianceFibre_periodic_budget L hg β hβ.le).filter_mono (ae_mono hκ)
    have hEq := (d.periodicEntropyFamily_centered_inverse_variance_lintegral hT
      lam hlam μ k β (by linarith)).filter_mono (ae_mono hκ')
    filter_upwards [hNb,hEq,hInv.filter_mono (ae_mono hκ')] with t hNb hEq hi
    refine (lintegral_add_right_withDensity_le_cell hcellL hcellR _ _
      ((((S.reciprocalVarianceFibre_measurable L hg).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal).pow_const β)
      ((g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)).trans
        (hNb.trans ?_)
    change (∫⁻ z, ENNReal.ofReal (((g.timeV (t,z))⁻¹)^β*L.density (t,z))
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B
    rw [← hEq]
    exact hi

end LSV
