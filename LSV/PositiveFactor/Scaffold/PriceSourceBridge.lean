/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PeriodicEntropyBridge

/-! removal of the artificial price dependence introduced by
periodisation/mollification. The pair (2,2) below is used only at FIXED
outer index, never as a uniform inverse-factor moment premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues

private theorem weighted_centered_square_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f l : X → ℝ) (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf : Integrable f ν) (hfl : Integrable (fun x => f x*l x) ν)
    (hfl₂ : Integrable (fun x => f x*(l x)^2) ν) :
    let m := (∫ x, f x*l x ∂ν)/(∫ x, f x ∂ν)
    Integrable (fun x => f x*(l x-m)^2) ν ∧
    (∫ x, f x*(l x-m)^2 ∂ν) ≤ ∫ x, f x*(l x)^2 ∂ν := by
  intro m
  have he : (fun x => f x*(l x-m)^2) =
      fun x => f x*(l x)^2 - (2*m)*(f x*l x)+m^2*f x := by
    funext x
    ring
  rw [he]
  refine ⟨(hfl₂.sub (hfl.const_mul (2*m))).add (hf.const_mul (m^2)), ?_⟩
  have hExpand := integral_add (hfl₂.sub (hfl.const_mul (2*m))) (hf.const_mul (m^2))
  simp only [Pi.sub_apply] at hExpand
  rw [hExpand,integral_sub hfl₂ (hfl.const_mul (2*m)),integral_const_mul,integral_const_mul]
  have hmass : 0 ≤ ∫ x, f x ∂ν := integral_nonneg_of_ae hf0
  by_cases h : (∫ x,f x ∂ν)=0
  · have hm : m = 0 := by simp [m,h]
    simp [hm]
  · have hm : m*(∫ x,f x ∂ν) = ∫ x,f x*l x ∂ν :=
      div_mul_cancel₀ _ h
    nlinarith only [congrArg (fun u : ℝ => m*u) hm, mul_nonneg (sq_nonneg m) hmass]

theorem positive_fixed_torus_logX_fourth_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives) (hx : ∀ w, h.ellX w = 0) :
    let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
    Tendsto (fun j =>
      let k := Q.subsequence j
      let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
      ∫ w, (g.timeLogX w)^4*(F.limit k).density w ∂(F.systems k).occupationBase)
      atTop (𝓝 0) := by
  intro F
  let Ω := (compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))
  let W := fun k (w : CoefficientSpace) => (d.classicalLogField (1,0) k w)^4
  have hW (k : ℕ) : Measurable (W k) :=
    (((d.classicalScalarCurve hT k 1 (by norm_num) initial).smooth_timeLogX
      (d.classicalScalarCurve_profile hT k 1 (by norm_num)
        initial)).continuous.pow 4).measurable
  have hG : d.HasClassicalGrowth W := by
    have hg := ((d.classical_log_growth h).1.sq).sq
    convert hg using 1
    funext k w
    dsimp [W]
    ring
  have hlim : ∀ᵐ w ∂Ω, Tendsto (fun k => centeredSourceField W k w) atTop (𝓝 0) := by
    have ht := (originalLogVarianceApproximation_derivative_properties d.T d.ell h.ellX
      d.ell_measurable h.ellX_measurable d.ell_subquadratic h.ellX_growth (1,0) h.ellX_weak).2
    rw [← compactTime_prod_volume] at ht
    filter_upwards [ht] with w hw
    rw [hx w] at hw
    have hw' := hw.pow 4
    change Tendsto _ atTop (𝓝 ((0 : ℝ)^4)) at hw'
    rw [zero_pow (by norm_num : (4 : ℕ) ≠ 0)] at hw'
    apply hw'.congr
    intro k
    unfold centeredSourceField W
    rw [d.classical_log_field_identification]
    simp only [add_sub_cancel_right,Prod.eta]
  obtain ⟨_,hj,hconv⟩ := positive_fixed_torus_source_product_limit Q hi₀ W hW hG (fun _ => 0)
    measurable_const hlim
  have htA : Tendsto (fun j =>
      ∫ w, centeredSourceField W (Q.subsequence j) w *
        d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial
          (Q.subsequence j) w ∂Ω) atTop (𝓝 0) := by
    have ht := ae_all_iff.mpr (fun j =>
      d.periodicEntropyFamilyDensity_nonnegative hT 1 (by norm_num)
        initial (Q.subsequence j))
    apply hconv.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ht] with w hw
    rw [zero_mul,sub_zero]
    exact abs_of_nonneg (mul_nonneg (by unfold centeredSourceField W; positivity) (hw j))
  apply htA.congr
  intro j
  let k := Q.subsequence j
  let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
  let S := F.systems k
  let L := F.limit k
  let U := centeredSourceField W k
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)=_
    congr 1 <;> ring
  have hU (w : CoefficientSpace) : U (w.1,w.2-c) = (g.timeLogX w)^4 := by
    rw [hc]
    change W k (w.1,(w.2.1-driftTorusRadius k+driftTorusRadius k,
      w.2.2-driftTorusRadius k+driftTorusRadius k))=_
    rw [sub_add_cancel,sub_add_cancel,Prod.eta]
    rfl
  obtain ⟨_,_,hBound⟩ := d.classical_actual_uniform_weight_powers hT 1 (by norm_num)
    initial hi₀ W hW hG 1 (by norm_num)
  have hI₀ : Integrable (fun w => L.density w*U (w.1,w.2-c)) S.occupationBase := by
    have hh := (hBound k S L).1
    change Integrable (fun w => L.density w*|(g.timeLogX w)^4|^(1 : ℝ)) S.occupationBase at hh
    simpa only [hU,Real.rpow_one,abs_of_nonneg (by positivity : 0 ≤ (g.timeLogX _)^4)] using hh
  have he := (S.centered_weighted_integrability_and_integral L U hI₀).2
  change (∫ w, d.periodicEntropyFamilyDensity hT 1 (by norm_num)
    initial k w * U w ∂Ω) =
    ∫ w, L.density w*U (w.1,w.2-c) ∂S.occupationBase at he
  calc
    _ = ∫ w, d.periodicEntropyFamilyDensity hT 1 (by norm_num)
        initial k w * U w ∂Ω :=
      integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
    _ = ∫ w, L.density w*U (w.1,w.2-c) ∂S.occupationBase := he
    _ = _ := integral_congr_ae (ae_of_all _ (fun w => by
      change L.density w*U (w.1,w.2-c) = (g.timeLogX w)^4*L.density w
      rw [hU]
      exact mul_comm _ _))

private theorem weighted_fibre_integrable (L : ℝ) (p F : ℝ → ℝ)
    (hp : IntegrableOn p (Icc 0 L)) (hF : Continuous F) :
    IntegrableOn (fun y => F y*p y) (Icc 0 L) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  exact hp.bdd_mul hF.measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono hB)

private def raw_Hx_weight {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.limitCalibratedFlux L.density w * (g.timeLogX (w.1.1,(w.1.2,w.2)))^2

-- The raw squared score dominates the actual conditionally centred source.
private theorem Hx_integral_le_raw {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Amax : ℝ) (hA : ∀ t x, g.a (t,x) ≤ Amax)
    (hiR : Integrable (raw_Hx_weight S L) (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) :
    (∫ w, S.limitEntropyHxDensity L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) ≤
      Amax * ∫ w, raw_Hx_weight S L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let ν := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let p := fun w : (ℝ×ℝ)×ℝ => L.density (w.1.1,(w.1.2,w.2))
  have hi := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly L.density
    (L1.integrable_coeFn L.density)
  have hpi := ((integrable_prod_iff hi.aestronglyMeasurable).1 hi).1
  have hp0 : ∀ᵐ tx ∂μ, ∀ᵐ y ∂ν, 0 ≤ p (tx,y) := by
    apply Measure.ae_ae_of_ae_prod (p := fun w => 0 ≤ p w)
    have hle : (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly) ≤
        (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact (measurePreserving_prodAssoc (activeTimeMeasure g.T)
      (volume.restrict (Icc 0 g.initial.Lx)) ν).quasiMeasurePreserving.ae
      (L.nonnegative.filter_mono (ae_mono hle))
  have ht : ∀ᵐ tx ∂μ, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hxi : Integrable (S.limitEntropyHxDensity L) (μ.prod ν) :=
    (S.actual_entropyHx_density_L1 hg L).1
  have hiR' : Integrable (raw_Hx_weight S L) (μ.prod ν) := hiR
  change (∫ w, S.limitEntropyHxDensity L w ∂μ.prod ν) ≤
    Amax * ∫ w, raw_Hx_weight S L w ∂μ.prod ν
  rw [← integral_const_mul, integral_prod _ hxi, integral_prod _ (hiR'.const_mul Amax)]
  apply integral_mono_ae hxi.integral_prod_left (hiR'.const_mul Amax).integral_prod_left
  filter_upwards [hpi,hp0,ht] with tx hpi hp0 ht
  let V := fun y => g.timeV (tx.1,(tx.2,y))
  let l := fun y => g.timeLogX (tx.1,(tx.2,y))
  let f := fun y => V y*p (tx,y)
  let Z := ∫ y, f y ∂ν
  let m := (∫ y, f y*l y ∂ν)/Z
  let c := g.q tx/Z
  have ht' : tx.1 ∈ Icc 0 g.T := ⟨ht.1.le,ht.2⟩
  have hq : 0 < g.q tx := g.positive_q tx.1 ht' tx.2
  have hV : Continuous V := hg.V.continuous.comp (by fun_prop)
  have hl : Continuous l := (g.smooth_timeLogX hg).continuous.comp (by fun_prop)
  have hf0 : ∀ᵐ y ∂ν, 0 ≤ f y := hp0.mono (fun y hy =>
    mul_nonneg ((g.coeff tx.1).pV (tx.2,y)).le hy)
  have hf : Integrable f ν := weighted_fibre_integrable _ _ _ hpi hV
  have hfl : Integrable (fun y => f y*l y) ν := by
    have hh := weighted_fibre_integrable g.initial.Ly (fun y => p (tx,y))
      (fun y => V y*l y) hpi (hV.mul hl)
    exact hh.congr (ae_of_all _ (fun y => by dsimp [f]; ring))
  have hfl₂ : Integrable (fun y => f y*(l y)^2) ν := by
    have hh := weighted_fibre_integrable g.initial.Ly (fun y => p (tx,y))
      (fun y => V y*(l y)^2) hpi (hV.mul (hl.pow 2))
    exact hh.congr (ae_of_all _ (fun y => by dsimp [f]; ring))
  have hm : S.limitCovarianceMeanField L tx = m := by
    unfold ClassicalSelectedFiniteDensitySequence.limitCovarianceMeanField
      ClassicalSelectedFiniteDensitySequence.limitSourceMoment
    rw [div_div_div_cancel_right₀ hq.ne']
    dsimp [m,Z,f,V,p,l]
    congr 2
    funext y
    ring
  have hF (y : ℝ) : g.limitCalibratedFlux L.density (tx,y) = c*f y := by
    unfold ClassicalPeriodicScalarCurve.limitCalibratedFlux Calibration.flux Calibration.conditionalMoment
      Calibration.moment ClassicalPeriodicScalarCurve.limitAssociatedVariance
      ClassicalPeriodicScalarCurve.limitAssociatedDensity
    change f y / (Z / g.q tx) = _
    rw [div_div_eq_mul_div]
    dsimp [c]
    ring
  have hc : 0 ≤ c := div_nonneg hq.le (integral_nonneg_of_ae hf0)
  have ha : 0 ≤ g.a tx := (g.positive_a tx.1 tx.2).le
  have hVar := weighted_centered_square_le f l hf0 hf hfl hfl₂
  calc
    _ = (g.a tx*c)*(∫ y,f y*(l y-m)^2 ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change g.a tx*(l y-S.limitCovarianceMeanField L tx)^2*g.limitCalibratedFlux L.density (tx,y) =
        g.a tx*c*(f y*(l y-m)^2)
      rw [hm,hF]
      ring
    _ ≤ (g.a tx*c)*(∫ y,f y*(l y)^2 ∂ν) := mul_le_mul_of_nonneg_left hVar.2 (mul_nonneg ha hc)
    _ ≤ (Amax*c)*(∫ y,f y*(l y)^2 ∂ν) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA tx.1 tx.2) hc)
      (integral_nonneg_of_ae (hf0.mono (fun y hy => mul_nonneg hy (sq_nonneg _))))
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change (Amax*c)*(f y*(l y)^2) = Amax*(g.limitCalibratedFlux L.density (tx,y)*(l y)^2)
      rw [hF]
      ring


-- Integrate a nonnegative measurable field from a uniform bound on its
-- time slices, retaining the exact finite horizon factor.
private theorem nonnegative_slice_power_budget {X : Type*} [MeasurableSpace X]
    (T : ℝ) (hT : 0 < T) (ν : Measure X) [SFinite ν]
    (f : ℝ×X → ℝ) (hf : Measurable f) (h₀ : ∀ᵐ w ∂(activeTimeMeasure T).prod ν, 0 ≤ f w)
    (B : ℝ)
    (hB : ∀ᵐ t ∂activeTimeMeasure T,
      Integrable (fun z => f (t,z)) ν ∧ (∫ z, f (t,z) ∂ν) ≤ B) :
    Integrable f ((activeTimeMeasure T).prod ν) ∧
      (∫ w, f w ∂(activeTimeMeasure T).prod ν) ≤ T*B := by
  let l := fun t => ∫ z, f (t,z) ∂ν
  have hl : Measurable l := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hnon := Measure.ae_ae_of_ae_prod h₀
  have hlI : Integrable l (activeTimeMeasure T) := by
    refine (integrable_const B).mono' hl.aestronglyMeasurable ?_
    filter_upwards [hB,hnon] with t ht ht₀
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae ht₀)]
    exact ht.2
  have he : l =ᵐ[activeTimeMeasure T] fun t => ∫ z, ‖f (t,z)‖ ∂ν := by
    filter_upwards [hnon] with t ht
    exact integral_congr_ae (ht.mono (fun _ hz => (Real.norm_of_nonneg hz).symm))
  have hi := (integrable_prod_iff hf.aestronglyMeasurable).2
    ⟨hB.mono (fun _ ht => ht.1),hlI.congr he⟩
  refine ⟨hi,?_⟩
  rw [integral_prod f hi]
  calc
    _ ≤ ∫ _ : ℝ, B ∂activeTimeMeasure T :=
      integral_mono_ae hlI (integrable_const B) (hB.mono (fun _ ht => ht.2))
    _ = _ := by
      simp [activeTimeMeasure,integral_const,measureReal_def,Real.volume_Ioc,hT.le]

private theorem Hx_raw_integral_budget {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (B : ℝ) (hB : 0 ≤ B)
    (hcond : let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
      let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
      ∀ᵐ t ∂activeTimeMeasure g.T,
        let p := fun z => L.density (t,z)
        let V := fun z => g.timeV (t,z)
        let q := fun x => g.q (t,x)
        let M := Calibration.conditionalMoment (ν := ψ) p V q
        Integrable (fun z => (V z/M z.1)^2*p z) (ϕ.prod ψ) ∧
          (∫ z, (V z/M z.1)^2*p z ∂ϕ.prod ψ) ≤ B)
    (hL4 : Integrable (fun w => (g.timeLogX w)^4*L.density w) S.occupationBase) :
    Integrable (raw_Hx_weight S L) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∫ w, raw_Hx_weight S L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) ≤
        (g.T*B)^((1 : ℝ)/2) *
        (∫ w, (g.timeLogX w)^4*L.density w ∂S.occupationBase)^((1 : ℝ)/2) := by
  let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let μ := activePriceMeasure g.T g.initial.Lx
  let Ω := activeJointMeasure g.T g.initial.Lx g.initial.Ly
  let Γ := (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
  let p := g.limitAssociatedDensity L.density
  let V := g.limitAssociatedVariance
  let M := Calibration.conditionalMoment (ν := ψ) p V g.q
  let W := fun w : (ℝ × ℝ) × ℝ => V w/M w.1
  let X := fun w : (ℝ × ℝ) × ℝ => g.timeLogX (w.1.1,(w.1.2,w.2))
  let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving shift Ω Γ :=
    measurePreserving_prodAssoc (activeTimeMeasure g.T) ϕ ψ
  have hp : Measurable p := (Lp.stronglyMeasurable L.density).measurable.comp shift.measurable
  have hV : Measurable V := hg.V.continuous.measurable.comp shift.measurable
  have hW : Measurable W := hV.div ((conditionalMoment_measurable (ν := ψ) p V g.q hp hV
    g.continuous_q.measurable).comp measurable_fst)
  have hX : Measurable X := (g.smooth_timeLogX hg).continuous.measurable.comp shift.measurable
  have hle : Γ ≤ (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hpΓ := L.nonnegative.filter_mono (ae_mono hle)
  have hp0 : ∀ᵐ w ∂Ω, 0 ≤ p w := hmp.quasiMeasurePreserving.ae hpΓ
  have ht : ∀ᵐ tx ∂μ, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hM : ∀ᵐ tx ∂μ, 0 ≤ M tx := by
    have hh := Measure.ae_ae_of_ae_prod (μ := μ) (ν := ψ) (p := fun w => 0 ≤ p w) hp0
    filter_upwards [hh,ht] with tx ht₀ ht
    have hV0 (y : ℝ) : 0 ≤ V (tx,y) := ((g.coeff tx.1).pV (tx.2,y)).le
    apply div_nonneg
    · exact integral_nonneg_of_ae (ht₀.mono (fun y hy => mul_nonneg (hV0 y) hy))
    · exact (g.positive_q tx.1 ⟨ht.1.le,ht.2⟩ tx.2).le
  have hW0 : ∀ᵐ w ∂Ω, 0 ≤ W w :=
    (Measure.quasiMeasurePreserving_fst.ae hM).mono (fun w hw =>
      div_nonneg ((g.coeff w.1.1).pV (w.1.2,w.2)).le hw)
  let R := fun w : ℝ×(ℝ×ℝ) => (W (shift.symm w))^2*L.density w
  have hR : Measurable R :=
    ((hW.comp shift.symm.measurable).pow_const 2).mul (Lp.stronglyMeasurable L.density).measurable
  have hR0 : ∀ᵐ w ∂Γ, 0 ≤ R w :=
    hpΓ.mono (fun w hw => mul_nonneg (sq_nonneg _) hw)
  have hRbd := nonnegative_slice_power_budget g.T g.input.hT (rectangleMeasure g.initial.Lx g.initial.Ly)
    R hR hR0 B hcond
  have hiW : Integrable (fun w => p w*(W w)^2) Ω :=
    (hmp.integrable_comp_of_integrable hRbd.1).congr (ae_of_all _ (fun w => by
      dsimp [R]
      rw [shift.symm_apply_apply]
      exact mul_comm _ _))
  have hIW : (∫ w, p w*(W w)^2 ∂Ω) ≤ g.T*B := by
    have hh := hmp.integral_comp shift.measurableEmbedding R
    apply le_trans _ hRbd.2
    rw [← hh]
    exact le_of_eq (integral_congr_ae (ae_of_all _ (fun w => by
      dsimp [R]
      rw [shift.symm_apply_apply]
      exact mul_comm _ _)))
  have htEq : activeTimeMeasure g.T = compactTimeMeasure g.T := restrict_Ioc_eq_restrict_Icc
  have hEq : Γ = S.occupationBase := by
    dsimp [Γ,ClassicalSelectedFiniteDensitySequence.occupationBase]
    rw [htEq]
  have hiX : Integrable (fun w => p w*(X w)^4) Ω :=
    (hmp.integrable_comp_of_integrable (hEq.symm ▸ hL4)).congr (ae_of_all _ (fun _ => mul_comm _ _))
  have hIX : (∫ w, p w*(X w)^4 ∂Ω) =
      ∫ w, (g.timeLogX w)^4*L.density w ∂S.occupationBase := by
    rw [← hEq, ← hmp.integral_comp shift.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  obtain ⟨hraw,hbd⟩ := Hx_weighted_square_bound p W X hp hW hX hp0 hW0 hiW hiX
  have hEqR (w : (ℝ × ℝ) × ℝ) :
      p w*(W w*(X w)^2) = raw_Hx_weight S L w := by
    unfold raw_Hx_weight ClassicalPeriodicScalarCurve.limitCalibratedFlux Calibration.flux
    change p w*(W w*(X w)^2) = V w*p w/M w.1*(X w)^2
    dsimp [W]
    ring
  refine ⟨hraw.congr (ae_of_all _ hEqR),?_⟩
  rw [← integral_congr_ae (ae_of_all _ hEqR),← hIX]
  exact hbd.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg_of_ae (hp0.mono (fun w hw => mul_nonneg hw (sq_nonneg _))))
      hIW (by norm_num))
    (Real.rpow_nonneg (integral_nonneg_of_ae (hp0.mono (fun w hw =>
      mul_nonneg hw (by positivity : 0 ≤ (X w)^4)))) _))


private theorem rectangular_continuous_weight_integrable {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (F : ℝ×(ℝ×ℝ) → ℝ) (hF : Continuous F) :
    Integrable (fun w => F w*L.density w) S.occupationBase := by
  let R := Icc 0 g.T ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hRmeas : MeasurableSet R := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hΩ : S.occupationBase = (volume : Measure (ℝ×(ℝ×ℝ))).restrict R := by
    change (volume.restrict (Icc 0 g.T)).prod
      ((volume.restrict (Icc 0 g.initial.Lx)).prod (volume.restrict (Icc 0 g.initial.Ly))) = _
    rw [Measure.prod_restrict,Measure.prod_restrict]
    rfl
  obtain ⟨B,hB⟩ := hR.exists_bound_of_continuousOn hF.continuousOn
  have hp := (L1.integrable_coeFn L.density).mono_measure S.occupationBase_le
  apply hp.bdd_mul hF.measurable.aestronglyMeasurable
  rw [hΩ]
  exact (ae_restrict_mem hRmeas).mono hB

private theorem entropyHx_time_integral_eq_joint {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    (∫ t, S.limitEntropyHxSource L t ∂activeTimeMeasure g.T) =
      ∫ w, S.limitEntropyHxDensity L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  let φ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let Γ := (activeTimeMeasure g.T).prod (φ.prod ψ)
  let Ω := activeJointMeasure g.T g.initial.Lx g.initial.Ly
  let f := S.limitEntropyHxDensity L
  let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  have hs : MeasurePreserving shift Ω Γ :=
    measurePreserving_prodAssoc (activeTimeMeasure g.T) φ ψ
  have hi : Integrable f Ω := (S.actual_entropyHx_density_L1 hg L).1
  have hi' : Integrable (f ∘ shift.symm) Γ := hs.symm.integrable_comp_of_integrable hi
  calc
    _ = ∫ w, (f ∘ shift.symm) w ∂Γ := (integral_prod _ hi').symm
    _ = _ := hs.symm.integral_comp shift.symm.measurableEmbedding f

theorem positive_torus_Hx_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    (hDer : d.ClassicalSourceDerivatives) (hx : ∀ w, hDer.ellX w = 0)
    (Amax : ℝ) (hAmax : 0 ≤ Amax)
    (hval : ∀ k w, originalLocalVarianceApproximation d.T d.amin k d.a w ≤ Amax) :
    let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
    Tendsto (fun j =>
      let k := Q.subsequence j
      ∫ t, (F.systems k).limitEntropyHxSource (F.limit k) t ∂activeTimeMeasure d.T)
      atTop (𝓝 0) := by
  intro F
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  obtain ⟨B,hB,h⟩ := d.classical_actual_uniform_conditional_budgets hT 1
    (by norm_num) initial hi₀ 2 2 2 (by norm_num) hconj
  let M := Amax*(d.T*B)^((1 : ℝ)/2)
  have hT4 := positive_fixed_torus_logX_fourth_tendsto Q hi₀ hDer hx
  let F4 := fun j =>
    let k := Q.subsequence j
    let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
    ∫ w, (g.timeLogX w)^4*(F.limit k).density w ∂(F.systems k).occupationBase
  have hc : Continuous (fun x : ℝ => x^((1 : ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hlim : Tendsto (fun j => M*(F4 j)^((1 : ℝ)/2)) atTop (𝓝 0) := by
    have hh : Tendsto ((fun x : ℝ => x^((1 : ℝ)/2)) ∘ F4) atTop
        (𝓝 ((0 : ℝ)^((1 : ℝ)/2))) := hc.continuousAt.tendsto.comp hT4
    rw [Real.zero_rpow (by norm_num : (1 : ℝ)/2 ≠ 0)] at hh
    have hu := hh.const_mul M
    rw [mul_zero] at hu
    exact hu
  refine squeeze_zero (fun j => ?_) (fun j => ?_) hlim
  · let k := Q.subsequence j
    let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
    let S := F.systems k
    let L := F.limit k
    let hg := d.classicalScalarCurve_profile hT k 1 (by norm_num) initial
    change 0 ≤ ∫ t, S.limitEntropyHxSource L t ∂activeTimeMeasure g.T
    exact integral_nonneg_of_ae ((S.actual_entropy_sources_nonnegative hg L).mono
      (fun _ ht => ht.2.2.1))
  · let k := Q.subsequence j
    let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
    let S := F.systems k
    let L := F.limit k
    let hg := d.classicalScalarCurve_profile hT k 1 (by norm_num) initial
    have hi4 := rectangular_continuous_weight_integrable S L _ ((g.smooth_timeLogX hg).continuous.pow 4)
    have hw := Hx_raw_integral_budget S hg L B hB (by
      dsimp only
      filter_upwards [h k S L] with t ht
      exact ⟨by simpa only [Real.rpow_two] using ht.1,
        by simpa only [Real.rpow_two] using ht.2.2.1⟩) hi4
    obtain ⟨hiR,hR⟩ := hw
    have ha (t x : ℝ) : g.a (t,x) ≤ Amax := by
      have he : g.a=(fun z => originalLocalVarianceApproximation d.T d.amin k d.a
          (z.1,z.2-driftTorusRadius k)) :=
        (d.scalarWeakInput_identification hT k 1 (by norm_num) initial).1
      rw [he]
      exact hval k (t,x-driftTorusRadius k)
    change (∫ t, S.limitEntropyHxSource L t ∂activeTimeMeasure g.T) ≤ _
    rw [entropyHx_time_integral_eq_joint S hg L]
    exact (Hx_integral_le_raw S hg L Amax ha hiR).trans (by
      have hh := mul_le_mul_of_nonneg_left hR hAmax
      rw [← mul_assoc] at hh
      exact hh)

end
end LSV.PositiveFactor.Scaffold
