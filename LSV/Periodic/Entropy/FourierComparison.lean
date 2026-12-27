/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Lemma1512
import LSV.StrongExistence.ActualFourierClassicalTests
import LSV.StrongExistence.WeakRelativeEntropyUniqueness

/-! The Fourier admissibility theorem applies to the actual solution
appearing in Proposition 15.13. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- Weak price derivatives agree on the full product measure when they
differentiate the same periodic density. -/
theorem periodic_price_weak_derivative_unique {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (p D E : ℝ × (ℝ × ℝ) → ℝ)
    (hD : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0))
    (hE : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p E (1,0)) :
    D =ᵐ[activeRectMeasure T Lx Ly] E := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Ly))
    (volume.restrict (Icc 0 Lx))
  let s := torusSpaceTimeSwap_measurePreserving T Ly Lx
  have hd := periodic_price_full_weak_fibres T Lx Ly hx hy p D hD
  have he := periodic_price_full_weak_fibres T Lx Ly hx hy p E hE
  have hh : ∀ᵐ ty ∂activePriceMeasure T Ly,
      (fun x => D (ty.1,(x,ty.2))) =ᵐ[volume.restrict (Icc 0 Lx)] (fun x => E (ty.1,(x,ty.2))) := by
    filter_upwards [hd,he] with ty hd he
    exact hd.derivative_unique he hx
  have dI := (s.comp e).integrable_comp_of_integrable hD.2.1
  have eI := (s.comp e).integrable_comp_of_integrable hE.2.1
  have h := ae_eq_prod_of_ae_fibres _ _ dI.aemeasurable eI.aemeasurable hh
  have hs := e.symm.quasiMeasurePreserving.ae h
  have hr := (torusSpaceTimeSwap_measurePreserving T Lx Ly).quasiMeasurePreserving.ae hs
  change ∀ᵐ w ∂activeRectMeasure T Lx Ly, D w=E w
  simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply,torusSpaceTimeSwap_involutive] using hr

namespace ClassicalPeriodicScalarCurve

/-- The prescribed Fourier price curve is a classical solution of the
same scalar equation used for weak–strong uniqueness. -/
def scalarPriceCurve (g : ClassicalPeriodicScalarCurve) :
    ClassicalScalarPriceCurve g.coeff g.T g.initial.Lx where
  density := g.q
  temporalDerivative w := (scalarProductJet g.a g.density.jet 2 w+scalarProductJet g.a g.density.jet 1 w)/2
  continuous_density := g.continuous_q.continuousOn
  continuous_temporalDerivative := (((scalarProductJet_continuous g.a g.smooth_a g.density.jet
    g.density.continuous 2).add (scalarProductJet_continuous g.a g.smooth_a g.density.jet
      g.density.continuous 1)).div_const 2).continuousOn
  time_derivative t ht x _ :=
    (g.density.time_equation 0 t (Ioo_subset_Icc_self ht) x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  spatial_regular t _ := (g.smooth_q_slice t).of_le (by simp)
  periodic t _ := g.periodic_q t
  forward t _ x _ := by
    have h₁ (x : ℝ) := (scalarProductJet_hasDerivAt g.a g.smooth_a g.density.jet g.density.spatial 0 t x).deriv
    have d₁ := scalarProductJet_hasDerivAt g.a g.smooth_a g.density.jet g.density.spatial 0 t x
    have d₂ := scalarProductJet_hasDerivAt g.a g.smooth_a g.density.jet g.density.spatial 1 t x
    have he : deriv (fun y => g.a (t,y)*g.q (t,y))=fun y => scalarProductJet g.a g.density.jet 1 (t,y) :=
      funext h₁
    unfold scalarForward
    rw [g.coeff_a t,he]
    exact ((d₂.add d₁).div_const 2).deriv.symm

end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- The selected moment is the variance-weighted conditional mean of
the same density, with the original prescribed scalar marginal. -/
theorem actual_varianceMoment (L : S.StrongDensityLimit)
    (p : PeriodicFisherDensity g.T g.initial.Lx g.initial.Ly) (hp : p.density=L.density) (tx : ℝ × ℝ) :
    g.limitConditionalMoment L.density tx=p.varianceMoment g.timeV g.q tx := by
  unfold PeriodicFisherDensity.varianceMoment PeriodicFisherDensity.varianceNumerator
  rw [hp]
  rfl

/-- The generator on the selected Fourier limit has exactly the
calibrated fluxes used by Proposition 15.13. -/
theorem actual_forwardFluxes_model (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (p : PeriodicFisherDensity g.T g.initial.Lx g.initial.Ly) (hp : p.density=L.density) (j : Fin 6) :
    g.forwardJetFluxes L.density j =ᵐ[μ]
      p.forwardFluxes g.coeff (p.varianceMoment g.timeV g.q) j := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hm := S.limit_mixed_flux_model_identity hg L.index L.strict_index _ L.strong L.nonnegative L.support
  have hm' := e.symm.quasiMeasurePreserving.ae hm
  have hMom (tx : ℝ × ℝ) :
      g.limitConditionalMoment L.density tx=p.varianceMoment g.timeV g.q tx :=
    S.actual_varianceMoment L p hp tx
  have hprice (w : ℝ × (ℝ × ℝ)) :
      g.limitPriceFlux L.density ((w.1,w.2.1),w.2.2) =
        p.priceFlux g.coeff (p.varianceMoment g.timeV g.q) w := by
    change g.a (w.1,w.2.1)*((g.coeff w.1).V w.2*L.density w/
      g.limitConditionalMoment L.density (w.1,w.2.1))=
      ((g.coeff w.1).a w.2.1*(g.coeff w.1).V w.2)*p.density w/
        p.varianceMoment g.timeV g.q (w.1,w.2.1)
    rw [g.coeff_a w.1,hMom,hp]
    ring
  have hF (w : ℝ × (ℝ × ℝ)) :
      g.limitFactorDiffusionFlux L.density ((w.1,w.2.1),w.2.2) = p.factorFlux g.coeff w := by
    unfold ClassicalPeriodicScalarCurve.limitFactorDiffusionFlux PeriodicFisherDensity.factorFlux
    rw [hp]
    rfl
  have hB (w : ℝ × (ℝ × ℝ)) :
      g.limitFactorDriftFlux L.density ((w.1,w.2.1),w.2.2) = p.driftFlux g.coeff w := by
    unfold ClassicalPeriodicScalarCurve.limitFactorDriftFlux PeriodicFisherDensity.driftFlux
    rw [hp]
    rfl
  filter_upwards [hm'] with w hw
  have hM : g.limitMixedFlux L.density ((w.1,w.2.1),w.2.2) =
      p.mixedFlux g.coeff (p.varianceMoment g.timeV g.q) w := by
    change g.limitMixedFlux L.density ((w.1,w.2.1),w.2.2)=
      (g.coeff w.1).rho w.2*(g.coeff w.1).eta w.2.2*
        Real.sqrt (g.a (w.1,w.2.1)*((g.coeff w.1).V w.2/g.limitConditionalMoment L.density (w.1,w.2.1)))*
          L.density w at hw
    rw [hw,hMom]
    unfold PeriodicFisherDensity.mixedFlux PeriodicLSVCoefficients.classicalMixedKernel
    rw [hp,g.coeff_a w.1]
    rw [← mul_div_assoc,Real.sqrt_div (mul_pos (g.positive_a w.1 w.2.1) ((g.coeff w.1).pV w.2)).le]
    ring
  fin_cases j <;> simp [ClassicalPeriodicScalarCurve.forwardJetFluxes,
    ClassicalPeriodicScalarCurve.limitGeneratorFluxes,PeriodicFisherDensity.forwardFluxes,periodicGeneratorJetFluxes,
    hprice,hM,hF,hB]

/-- The tilted mean of the variance derivative and the centered Fourier
price score agree with the fields of the weak density. -/
theorem actual_centered_score_model (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (p : PeriodicFisherDensity g.T g.initial.Lx g.initial.Ly) (hp : p.density=L.density)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hD : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (g.coeff w.1).V w.2
    ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
      p.tiltedVarianceLogDerivative g.timeV Vx tx = S.limitCovarianceMeanField L tx ∧
      g.qx tx/g.q tx+(p.varianceMomentLogDerivative g.timeV Vx g.q g.qx tx-
        p.tiltedVarianceLogDerivative g.timeV Vx tx) = S.rawPriceDerivativeMean L D tx := by
  intro Vx
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure g.T) (volume.restrict (Icc 0 g.initial.Lx)) ν
  have hgrad := (p.density_gradients g.initial.hLx g.initial.hLy).1
  have hDE := periodic_price_weak_derivative_unique g.initial.hLx g.initial.hLy
    p.density D p.priceDerivative (hp ▸ hD) hgrad
  have hEq := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hDE)
  have hcVx : Continuous Vx := by
    have he : Vx=spatialTimeDerivative g.timeV (1,0) := by
      funext w
      exact (spatialTimeDerivative_x_slice g.timeV hg.V w.1 w.2).symm
    rw [he]
    exact (smooth_spatialTimeDerivative g.timeV hg.V (1,0)).continuous
  have hA := (e.integrable_comp_of_integrable
    (periodicTimeTest_product_integrable _ _ _ _ hgrad.2.1 g.timeV hg.V.continuous)).prod_right_ae
  have hB := (e.integrable_comp_of_integrable
    (periodicTimeTest_product_integrable _ _ _ _ (p.density_L2.integrable (by norm_num)) Vx hcVx)).prod_right_ae
  have hM := S.limit_conditional_moment_positive hg L.index L.strict_index _ L.strong L.nonnegative L.support
  filter_upwards [hEq,hA,hB,hM,g.active_q_positive] with tx hEq hA hB hM hq
  have hNA : p.varianceNumerator g.timeV tx=S.rawVarianceMoment L tx := by
    unfold PeriodicFisherDensity.varianceNumerator rawVarianceMoment
    rw [hp]
    rfl
  have hM' := (S.actual_varianceMoment L p hp tx).symm ▸ hM
  have hN : S.rawVarianceMoment L tx ≠ 0 := by
    change 0<p.varianceNumerator g.timeV tx/g.q tx at hM'
    rw [hNA] at hM'
    intro hz
    rw [hz,zero_div] at hM'
    exact (lt_irrefl _ hM')
  have hn := S.limitCovarianceMeanField_eq_raw L tx.1 tx.2 hq.ne'
  have hn' : p.tiltedVarianceLogDerivative g.timeV Vx tx=S.limitCovarianceMeanField L tx := by
    unfold PeriodicFisherDensity.tiltedVarianceLogDerivative
    rw [hNA,hn]
    unfold PeriodicFisherDensity.varianceNumerator
    rw [hp]
  change Integrable (fun y => p.priceDerivative (tx.1,(tx.2,y))*g.timeV (tx.1,(tx.2,y))) ν at hA
  change Integrable (fun y => p.density (tx.1,(tx.2,y))*Vx (tx.1,(tx.2,y))) ν at hB
  have hA' : Integrable (fun y => g.timeV (tx.1,(tx.2,y))*p.priceDerivative (tx.1,(tx.2,y))) ν := by simpa only [mul_comm] using hA
  have hB' : Integrable (fun y => Vx (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))) ν := by simpa only [mul_comm] using hB
  have hInt : (∫ y, g.timeV (tx.1,(tx.2,y))*p.priceDerivative (tx.1,(tx.2,y)) ∂ν) =
      ∫ y, g.timeV (tx.1,(tx.2,y))*D (tx.1,(tx.2,y)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hEq] with y hy
    exact congrArg (g.timeV (tx.1,(tx.2,y))*·) hy.symm
  refine ⟨hn',?_⟩
  unfold PeriodicFisherDensity.varianceMomentLogDerivative PeriodicFisherDensity.varianceMomentDerivative
    PeriodicFisherDensity.varianceMoment PeriodicFisherDensity.tiltedVarianceLogDerivative
  rw [hNA]
  unfold PeriodicFisherDensity.varianceNumeratorDerivative PeriodicFisherDensity.varianceNumerator
    rawPriceDerivativeMean
  rw [integral_add hA' hB',hInt]
  change _ = (∫ y, g.timeV (tx.1,(tx.2,y))*D (tx.1,(tx.2,y)) ∂ν)/S.rawVarianceMoment L tx
  field_simp [hq.ne',hN]
  ring

/-- The selected Fourier density is admissible in the exact weak–strong
comparison, with its prescribed price curve, its own moment and its
original initial density. -/
theorem actual_entropy_admissibility (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ p : PeriodicFisherDensity g.T g.initial.Lx g.initial.Ly,
      p.density=L.density ∧ p.HasConditionalEntropyBound g.coeff g.q g.initial.p ∧
      TestsPeriodicForward g.T g.initial.Lx g.initial.Ly p.density g.initial.p
        (p.forwardFluxes g.coeff (p.varianceMoment g.timeV g.q)) := by
  obtain ⟨hLp,hE,D,Gx,Gy,hD,_,hGx,hGy,hX,hY,_,_,_,_,_,_,hEnt⟩ := DufetelleMath.MathematicalFinance.fourier_limit_entropy_admissibility S hg L
  let p : PeriodicFisherDensity g.T g.initial.Lx g.initial.Ly :=
    ⟨L.density,Gx,Gy,(by
      exact ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) L.nonnegative),hLp,hGx,hGy,hX,hY⟩
  have hp : p.density=L.density := rfl
  refine ⟨p,hp,?_,?_⟩
  · have hInitEq : (fun z : ℝ × ℝ => g.initial.p z*Real.log (g.initial.p z/g.q (0,z.1))) =
          fun z => g.initial.p z*g.initial.zeta z := by
      funext z
      unfold TorusLSVData.zeta
      rw [congrFun g.initial_q_eq z.1]
    have hInit : Continuous (fun z : ℝ × ℝ =>
        g.initial.p z*Real.log (g.initial.p z/g.q (0,z.1))) :=
      hInitEq ▸ (g.initial.sp.continuous.mul g.initial.smooth_zeta.continuous)
    have hE₀ : (∫ z, g.initial.p z*Real.log (g.initial.p z/g.q (0,z.1))
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) = g.initial.conditionalEntropy := by
      change (∫ z, (fun z : ℝ × ℝ => g.initial.p z*Real.log (g.initial.p z/g.q (0,z.1))) z
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) = _
      rw [hInitEq]
      exact (rectIntegral_eq_product_integral _ _ (fun z => g.initial.p z*g.initial.zeta z)
        (g.initial.sp.continuous.mul g.initial.smooth_zeta.continuous)).symm
    have hI := continuous_rect_integrable g.initial.Lx g.initial.Ly
      (fun x y => g.initial.p (x,y)*Real.log (g.initial.p (x,y)/g.q (0,x))) hInit
    refine ⟨hI,hE,?_⟩
    intro β hs hβ
    have hh := hEnt β hs hβ
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (g.coeff w.1).V w.2
    let M := p.varianceMoment g.timeV g.q
    let n := p.tiltedVarianceLogDerivative g.timeV Vx
    let Sx := fun tx : ℝ × ℝ => g.qx tx/g.q tx
    let mLog := p.varianceMomentLogDerivative g.timeV Vx g.q g.qx
    let A := p.entropyPriceField g.coeff M Sx mLog n
    let B := p.entropyFactorField g.coeff
    let F := p.entropyPriceSource g.coeff M Sx n
    let Z := p.entropyFactorSource g.coeff
    have hqx (t x : ℝ) : deriv (fun y => g.q (t,y)) x=g.qx (t,x) :=
      (g.q_slice_derivative t x).deriv
    dsimp only
    simp only [hE₀,hqx]
    let e := measurePreserving_prodAssoc (activeTimeMeasure g.T)
      (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
    have hc := e.symm.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (S.actual_centered_score_model hg L p hp D hD))
    have hA : A =ᵐ[μ] fun z =>
        Real.sqrt (g.a (z.1,z.2.1)*S.actualPriceWeight L z)*
          (2*Gx z-S.rawPriceDerivativeMean L D (z.1,z.2.1)*Real.sqrt (L.density z)) := by
      filter_upwards [hc] with z hz
      change n (z.1,z.2.1)=_ ∧ Sx (z.1,z.2.1)+(mLog (z.1,z.2.1)-n (z.1,z.2.1))=_ at hz
      unfold A PeriodicFisherDensity.entropyPriceField PeriodicFisherDensity.entropyVolatility M
      dsimp only
      rw [g.coeff_a z.1,← S.actual_varianceMoment L p hp,hz.2]
      rfl
    have hF : F =ᵐ[μ] fun z =>
        let tx := (z.1,z.2.1)
        let a := g.a tx
        let w := S.actualPriceWeight L z
        let c := g.qx tx/g.q tx+partialY g.a tx/a+1
        Real.sqrt (L.density z)*
          (-g.timeK z-Real.sqrt (a*w)*(g.timeLogX z-S.limitCovarianceMeanField L tx)/2+
            Real.sqrt (a*w)*c*(w⁻¹-1)/2) := by
      filter_upwards [hc] with z hz
      change n (z.1,z.2.1)=_ ∧ _ at hz
      have ha := (smooth_slice_derivative_y g.a g.smooth_a z.1 z.2.1).deriv
      unfold F PeriodicFisherDensity.entropyPriceSource PeriodicFisherDensity.entropyVolatility
        PeriodicFisherDensity.entropyScalar M
      dsimp only
      rw [g.coeff_a z.1,ha,← S.actual_varianceMoment L p hp,hz.1]
      rfl
    convert hh using 1
    · congr 1
      apply congrArg (· / 2)
      apply integral_congr_ae
      filter_upwards [hA] with z hz
      change β z.1*((A z)^2+2*g.timeRho z*A z*B z+(B z)^2) = _
      rw [hz]
      rfl
    · apply integral_congr_ae
      filter_upwards [hA,hF] with z ha hf
      change β z.1*(A z*F z+B z*Z z) = _
      rw [ha,hf]
      rfl
  · have h := S.testsPeriodicForward hg L
    intro φ hφ per β β' K hβ hβ' hder hT
    have hh := h φ hφ per β β' K hβ hβ' hder hT
    unfold periodicForwardPairing at hh ⊢
    convert hh using 3
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [S.actual_forwardFluxes_model hg L p hp j] with w hw
    rw [← hw]

/-- Every selected Fourier limit agrees with the classical solution in
space-time and in its torus law against every test at every time. -/
theorem proposition1513_fourier (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (p₂ : ClassicalCalibratedPeriodicSolution g.coeff g.T g.initial.Lx g.initial.Ly)
    (hj : ContinuousSpatialJet p₂.density g.T g.initial.Lx g.initial.Ly)
    (hinit : g.initial.p =ᵐ[rectangleMeasure g.initial.Lx g.initial.Ly] fun z => p₂.density (0,z)) :
    L.density =ᵐ[μ] p₂.density ∧
    ∀ f : C(UnitAddTorus (Fin 2),ℝ), ∀ t ∈ Icc 0 g.T,
      (∫ z, f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) =
      ∫ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)*p₂.density (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
  let T := g.T
  let X := g.initial.Lx
  let Y := g.initial.Ly
  have hT := g.positive_T
  have hx := g.initial.hLx
  have hy := g.initial.hLy
  let U := Icc (0:ℝ) T ×ˢ Icc 0 X
  let K := Icc (0:ℝ) T ×ˢ (Icc 0 X ×ˢ Icc 0 Y)
  have kU : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have kK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have nU : U.Nonempty := ⟨(0,0),⟨⟨le_rfl,hT.le⟩,⟨le_rfl,hx.le⟩⟩⟩
  have nK : K.Nonempty := ⟨(0,(0,0)),⟨⟨le_rfl,hT.le⟩,⟨le_rfl,hx.le⟩,⟨le_rfl,hy.le⟩⟩⟩
  obtain ⟨u,_,hlo⟩ := kU.exists_isMinOn nU g.smooth_a.continuous.continuousOn
  obtain ⟨v,_,hvo⟩ := kK.exists_isMinOn nK hg.V.continuous.continuousOn
  obtain ⟨aHi,hahi⟩ := kU.exists_bound_of_continuousOn g.smooth_a.continuous.continuousOn
  obtain ⟨vHi,hvhi⟩ := kK.exists_bound_of_continuousOn hg.V.continuous.continuousOn
  have ha (tx : ℝ × ℝ) (ht : tx ∈ U) :
      (g.coeff tx.1).a tx.2 ∈ Icc (g.a u) aHi := by
    rw [g.coeff_a tx.1]
    exact ⟨hlo ht,(le_abs_self _).trans (hahi tx ht)⟩
  have hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂μ, (g.coeff w.1).V w.2 ∈ Icc (g.timeV v) vHi :=
    (active_rect_ae_cylinder T X Y).mono (fun w hw => ⟨hvo hw,(le_abs_self _).trans (hvhi w hw)⟩)
  have hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂μ, |(g.coeff w.1).rho w.2|≤g.rhoStar :=
    (active_rect_ae_cylinder T X Y).mono (fun w hw => g.correlation w.1 hw.1 w.2)
  have hd : SmoothPeriodicCoefficientFamily g.coeff T := by
    have hh : (fun w : ℝ × ℝ => (g.coeff w.1).a w.2)=g.a :=
      funext (fun w => congrFun (g.coeff_a w.1) w.2)
    exact ⟨hh ▸ g.smooth_a.contDiffOn,hg.drift.contDiffOn,hg.eta.contDiffOn,hg.V.contDiffOn,hg.rho.contDiffOn⟩
  have h₀ : (fun x => g.q (0,x)) =ᵐ[volume.restrict (Icc 0 X)] (fun x => p₂.price (0,x)) := by
    rw [g.initial_q_eq]
    filter_upwards [Measure.ae_ae_of_ae_prod hinit] with x hx
    exact integral_congr_ae hx
  obtain ⟨p,hp,hAd,hw⟩ := S.actual_entropy_admissibility hg L
  have hq : ∀ᵐ tx ∂activePriceMeasure T X,
      marginal Y (fun z => p.density (tx.1,z)) tx.2=g.q tx := by
    rw [hp]
    exact S.active_prescribed_marginal L.index L.strict_index _ L.strong
  have hp₀ : Integrable g.initial.p (rectangleMeasure X Y) :=
    continuous_rect_integrable _ _ (fun x y => g.initial.p (x,y)) g.initial.sp.continuous
  have perX (t : ℝ) (_ : t ∈ Icc 0 T) := g.coeffLx t
  have perY (t : ℝ) (_ : t ∈ Icc 0 T) := g.coeffLy t
  obtain ⟨_,_,hE⟩ := p₂.proposition1513_relative_entropy p hT hx hy perX perY hd hj
    (g.positive_a u.1 u.2) ((g.coeff v.1).pV v.2) g.rhoStar_lt_one ha hv hρ g.scalarPriceCurve h₀ hq
    g.initial.p hp₀ hAd hw
  have hR₀ : (∫ z, g.initial.p z*Real.log (g.initial.p z/p₂.density (0,z)) ∂rectangleMeasure X Y)=0 := by
    calc
      _ = ∫ _ : ℝ × ℝ, (0:ℝ) ∂rectangleMeasure X Y := by
        apply integral_congr_ae
        filter_upwards [hinit] with z hz
        rw [hz,div_self (p₂.positive 0 ⟨le_rfl,hT.le⟩ z).ne',Real.log_one,mul_zero]
      _ = _ := integral_zero _ _
  rw [hR₀] at hE
  simp only [zero_mul] at hE
  have hqEq := p₂.price_eq_scalar_curve g.scalarPriceCurve hT hx hy perX perY hd
    (g.positive_a u.1 u.2) (fun tx ht => (ha tx ht).1) h₀
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T X, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hq₂ := (hq.and ht).mono (fun tx hw => hw.1.trans (hqEq tx.1 hw.2 tx.2))
  have hEq := hp ▸ p₂.weak_density_eq_of_relative_entropy_nonpositive p hT.le hx.le hy hq₂ hE
  refine ⟨hEq,?_⟩
  intro f
  let ψ := fun z => f (normalizedTorusPoint X Y z)
  have hψ : Continuous ψ := f.continuous.comp (normalizedTorusPoint_continuous X Y)
  have hC : ContinuousOn (fun t => ∫ z, ψ z*p₂.density (t,z) ∂rectangleMeasure X Y) (Icc 0 T) := by
    refine (continuousOn_densityTestPairing_in_time hT.le hx.le hy.le p₂.density ψ hψ
      p₂.continuous_density).congr ?_
    intro t ht
    change (∫ z, ψ z*p₂.density (t,z) ∂rectangleMeasure X Y) =
      rectIntegral X Y (fun x y => p₂.density (t,(x,y))*ψ (x,y))
    rw [rectIntegral_eq_product_integral _ _ (fun z => p₂.density (t,z)*ψ z)
      ((p₂.spatial_regular t ht).continuous.mul hψ)]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => mul_comm _ _)
  have hW : ContinuousOn (fun t => ∫ z, f z
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) (Icc 0 T) := by
    simpa only [Function.comp_def,BoundedContinuousFunction.mkOfCompact_apply] using
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact f)).comp (S.torusLawReal_continuous hg L)).continuousOn
  apply Measure.eqOn_Icc_of_ae_eq volume hT.ne _ hW hC
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hh := S.torusLawReal_occupation_moments hg L f
  rw [compactTimeMeasure_eq_active] at hh
  filter_upwards [hh,Measure.ae_ae_of_ae_prod hEq] with t ht he
  refine ht.trans (integral_congr_ae ?_)
  exact he.mono (fun z hz => congrArg (ψ z*·) hz)

/-- The full sequence converges strongly in space-time to the density
of the classical solution, by precompactness and the Fourier conclusion
of Proposition 15.13. -/
theorem density_L1_tendsto_of_classical (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (p₂ : ClassicalCalibratedPeriodicSolution g.coeff g.T g.initial.Lx g.initial.Ly)
    (hj : ContinuousSpatialJet p₂.density g.T g.initial.Lx g.initial.Ly)
    (hinit : g.initial.p =ᵐ[rectangleMeasure g.initial.Lx g.initial.Ly] fun z => p₂.density (0,z)) :
    Tendsto S.densityL1 atTop (𝓝 L.density) := by
  let ν := (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
  let U := Ioc (0:ℝ) g.T ×ˢ (univ : Set (ℝ × ℝ))
  have hU : MeasurableSet U := measurableSet_Ioc.prod MeasurableSet.univ
  have hμ : μ = ν.restrict U := Measure.restrict_prod_eq_prod_univ _
  have hL := (S.proposition1513_fourier hg L p₂ hj hinit).1
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨j,_,hj'⟩ := strictMono_subseq_of_tendsto_atTop hf
  have hK := (S.density_L1_totallyBounded hg).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨p,_,k,hk,hlim⟩ := hK.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f (j n))))
  let i := (f ∘ j) ∘ k
  have hi : StrictMono i := hj'.comp hk
  have hlim : Tendsto (S.densityL1 ∘ i) atTop (𝓝 p) := hlim
  obtain ⟨m,hm,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  let r := i ∘ m
  have hr : StrictMono r := hi.comp hm
  have hrT : Tendsto (S.densityL1 ∘ r) atTop (𝓝 p) := hlim.comp hm.tendsto_atTop
  have hrep (n : ℕ) : S.densityL1 (r n) =ᵐ[ν] S.density (r n) :=
    (S.density_integrable (r n)).coeFn_toL1
  have hActual : ∀ᵐ w ∂ν, Tendsto (fun n => S.density (r n) w) atTop (𝓝 (p w)) := by
    filter_upwards [hae,(ae_all_iff).mpr hrep] with w hw hrep
    have he : (fun n => ((S.densityL1 ∘ i) (m n)) w)=(fun n => S.density (r n) w) := funext hrep
    rwa [he] at hw
  have hn : ∀ᵐ w ∂ν, 0 ≤ p w := by
    filter_upwards [hActual] with w hw
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hw
      (Filter.Eventually.of_forall (fun n => S.density_nonnegative (r n) w))
  have hs : ∀ᵐ w ∂ν, w.1 ∉ Ioc 0 g.T → p w=0 := by
    filter_upwards [hActual] with w hw
    intro ht
    have he : (fun n => S.density (r n) w)=(fun _ : ℕ => (0:ℝ)) :=
      funext (fun n => S.density_outside_time (r n) w ht)
    rw [he] at hw
    exact tendsto_nhds_unique hw tendsto_const_nhds
  have hmass : (∫ w, p w ∂ν)=g.T := by
    have he : (∫ w, p w ∂ν)=‖p‖ := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [hn] with w hw
      simp only [Real.norm_eq_abs,abs_of_nonneg hw]
    have hnorm : (fun n => ‖(S.densityL1 ∘ r) n‖)=(fun _ : ℕ => g.T) :=
      funext (fun n => S.densityL1_norm (r n))
    have h := hrT.norm
    rw [hnorm] at h
    exact he.trans (tendsto_nhds_unique h tendsto_const_nhds)
  let L' : S.StrongDensityLimit := ⟨r,hr,p,hrT,hn,hs,hmass⟩
  have hEq : p =ᵐ[μ] L.density :=
    (S.proposition1513_fourier hg L' p₂ hj hinit).1.trans hL.symm
  rw [hμ] at hEq
  have he : p=L.density := by
    apply Lp.ext
    filter_upwards [(ae_restrict_iff' hU).mp hEq,hs,L.support] with w hEq hs hs'
    by_cases hw : w.1 ∈ Ioc 0 g.T
    · exact hEq ⟨hw,mem_univ _⟩
    · exact (hs hw).trans (hs' hw).symm
  exact ⟨j ∘ k ∘ m,he ▸ hrT⟩

end ClassicalSelectedFiniteDensitySequence
end LSV
