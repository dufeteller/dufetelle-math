/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Model.WeakSolution
import LSV.StrongExistence.PositiveApproximationMarginal
import LSV.Classical.OriginalWholeSpaceMarginalConvergence
import Foundations.MeasureTheory.MarginalConvergence

/-! The selected positive-factor limit and the reciprocal-moment
argument use the same normalized conditional variance. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- The actual price marginal of the selected joint density is positive
almost everywhere on the open time interval. -/
theorem PositiveFactorWeakSolution.log_density_price_marginal_positive
    (S : PositiveFactorWeakSolution A P F μ I) :
    ∀ᵐ tx ∂((compactTimeMeasure A.T).prod (volume : Measure ℝ)),
      0 < wholeSpaceFactorIntegral S.common.density tx := by
  let d := F.coefficients 0
  let Q := scalarPathMarginal A.T A.T_pos.le S.scalarLaw
  let p := S.common.density
  obtain ⟨_,rep,hmix⟩ := d.gaussian_mixture_of_score_curve Q S.scalarScore A.D A.DD A.K A.K_nonneg
      A.measurable_D A.measurable_DD A.derivative_bounds A.weak A.continuous_a
  let q := scalarParametrixInitialMixture rep.coefficient (Q 0)
  have hc : ∀ᵐ t ∂compactTimeMeasure A.T, t ∈ Ioc 0 A.T := by
    change ∀ᵐ t ∂volume.restrict (Icc 0 A.T), t ∈ Ioc 0 A.T
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm]
    exact ae_restrict_mem measurableSet_Ioc
  have hi : ∀ᵐ t ∂compactTimeMeasure A.T, Integrable (fun z => p (t,z)) volume :=
    S.common.integrable.prod_right_ae
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const (S.common.measurable.stronglyMeasurable.comp_measurable
      MeasurableEquiv.prodAssoc.measurable).integral_prod_right'.measurable)).2
  filter_upwards [hc,hi,S.common.density_slices] with t ht htI hD
  let u : Icc (0 : ℝ) A.T := ⟨t,ht.1.le,ht.2⟩
  let f := fun x => ∫⁻ y, ENNReal.ofReal (p (t,(x,y)))
  have hp : Measurable (fun z : ℝ × ℝ => p (t,z)) :=
    S.common.measurable.comp (measurable_const.prodMk measurable_id)
  have hfm : Measurable f := hp.ennreal_ofReal.lintegral_prod_right'
  have hP : ((planarPathMarginal A.T A.T_pos.le S.common.pathLaw t : Measure (ℝ × ℝ))).map Prod.fst =
      volume.withDensity f := by
    ext J hJ
    rw [Measure.map_apply measurable_fst hJ, hD, withDensity_apply _ (measurable_fst hJ),
      withDensity_apply _ hJ]
    have he : Prod.fst ⁻¹' J = J ×ˢ (univ : Set ℝ) := by ext w; simp
    rw [he]
    change (∫⁻ z in J ×ˢ (univ : Set ℝ), ENNReal.ofReal (p (t,z))
      ∂((volume : Measure ℝ).prod volume)) = _
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact lintegral_prod _ hp.ennreal_ofReal.aemeasurable
  have hcal := congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) (S.common.calibrated u)
  rw [ProbabilityMeasure.toMeasure_map] at hcal
  have hsame : volume.withDensity f = volume.withDensity (fun x => ENNReal.ofReal (q (t,x))) :=
    (hP.symm.trans hcal).trans (hmix.2.2.1 t ht).2.2.2.symm
  have hfe := (withDensity_eq_iff_of_sigmaFinite hfm.aemeasurable
    (hmix.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable).mp hsame
  filter_upwards [hfe,htI.prod_right_ae] with x hx hxi
  have he := ofReal_integral_eq_lintegral_ofReal hxi (ae_of_all _ (fun y => S.common.nonnegative (t,(x,y))))
  change ENNReal.ofReal (wholeSpaceFactorIntegral p (t,x)) = f x at he
  rw [hx] at he
  exact ENNReal.ofReal_pos.mp (he.symm ▸ ENNReal.ofReal_pos.mpr (hmix.2.1 t ht x))

/-- The subsubsequence refines the actual common extraction. The limit
is the normalized conditional moment used in the very same price
coefficient. The original moment is recovered by the deterministic
factor `exp (F.c0 t)`. -/
theorem PositiveFactorWeakSolution.exists_selected_conditional_moment_subsequence
    (S : PositiveFactorWeakSolution A P F μ I) :
    let j := S.common.index
    let pn := F.outerDensity μ I
    let V := fun w => Real.exp (F.logV w)
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ tx ∂((compactTimeMeasure A.T).prod (volume : Measure ℝ)),
        Tendsto (fun n => wholeSpaceFactorIntegral (fun w => V w * pn (j (k n)) w) tx /
          wholeSpaceFactorIntegral (pn (j (k n))) tx)
          atTop (𝓝 (positiveModelMoment (F.coefficients 0) S.common.density tx)) := by
  intro j pn V
  let p := S.common.density
  let q := wholeSpaceFactorIntegral p
  let A₀ := wholeSpaceFactorIntegral (fun w => V w * p w)
  let qn := fun n => wholeSpaceFactorIntegral (pn (j n))
  let An := fun n => wholeSpaceFactorIntegral (fun w => V w * pn (j n) w)
  have hp := F.primitive_density_L1 μ I S.common
  have hV := F.primitive_variance_flux μ I S.common
  have hq := wholeSpaceFactorIntegral_integrable A.T p hp.integrable
  have hA := wholeSpaceFactorIntegral_integrable A.T _ hV.integrable
  have hqi := fun n => wholeSpaceFactorIntegral_integrable A.T _ (hp.approximants_integrable n)
  have hAi := fun n => wholeSpaceFactorIntegral_integrable A.T _ (hV.approximants_integrable n)
  have hqL : Tendsto (fun n => ∫ tx, |qn n tx-q tx| ∂(compactTimeMeasure A.T).prod volume) atTop (𝓝 0) :=
    factor_marginal_L1_tendsto _ _ _ _ _ hp.approximants_integrable hp.integrable hp.tendsto
  have hAL : Tendsto (fun n => ∫ tx, |An n tx-A₀ tx| ∂(compactTimeMeasure A.T).prod volume) atTop (𝓝 0) :=
    factor_marginal_L1_tendsto _ _ _ _ _ hV.approximants_integrable hV.integrable hV.tendsto
  obtain ⟨k₁,hk₁,hqa⟩ := exists_subsequence_ae_of_L1 qn q hqi hq hqL
  obtain ⟨k₂,hk₂,hAa⟩ := exists_subsequence_ae_of_L1 (fun n => An (k₁ n)) A₀
    (fun n => hAi (k₁ n)) hA (hAL.comp hk₁.tendsto_atTop)
  let shift : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hshift := measurePreserving_prodAssoc (compactTimeMeasure A.T) (volume : Measure ℝ) (volume : Measure ℝ)
  have hVm : Measurable V := (F.coefficients 0).ell_measurable.exp
  have hIdent := (Calibration.completedConditionalMoment_ae_identification
    (p ∘ shift) (V ∘ shift) (S.common.measurable.comp shift.measurable) (hVm.comp shift.measurable)
    (hshift.integrable_comp_of_integrable hp.integrable)
    (ae_of_all _ (fun w => S.common.nonnegative (shift w)))
    (ae_of_all _ (fun w _ => Real.exp_pos _))
    (hshift.integrable_comp_of_integrable hV.integrable)).1
  refine ⟨k₁ ∘ k₂,hk₁.comp hk₂,?_⟩
  filter_upwards [hqa,hAa,S.log_density_price_marginal_positive,hIdent] with tx hqa hAa hpos he
  have he' : positiveModelMoment (F.coefficients 0) p tx = A₀ tx / q tx := he hpos.ne'
  rw [he']
  exact hAa.div (hqa.comp hk₂.tendsto_atTop) hpos.ne'

end LSV.PositiveFactor
