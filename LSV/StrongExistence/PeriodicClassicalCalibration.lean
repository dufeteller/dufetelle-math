/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalSuperposition
import LSV.StrongExistence.PeriodicClassicalTorusCoefficients

/-! The quotient of the classical variance marginal by the price
marginal is the conditional mean of the same periodic stochastic law. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
  [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- On one classical time section, the marginal quotient gives the
conditional mean on the price circle. -/
theorem cellLaw_calibration
    (t : ℝ) (ht : t ∈ Icc 0 T) (hy : 0 < Ly) (perX : (d t).Lx = Lx) (perY : (d t).Ly = Ly)
    (M : AddCircle Lx → ℝ) (V : AddCircle Lx × AddCircle Ly → ℝ)
    (hM : Measurable M) (hV : Measurable V)
    (hMe : ∀ x : ℝ, M (x : AddCircle Lx) =
      classicalConditionalMoment Ly (fun z => p.density (t,z)) (d t).V x)
    (hVe : ∀ z, V (rectangularTorusPoint Lx Ly z) = (d t).V z) :
    let Q := (p.cellLaw t ht : Measure (ℝ × ℝ))
    let obs := fun x : ℝ × ℝ => (x.1 : AddCircle Lx)
    Integrable (V ∘ rectangularTorusPoint Lx Ly) Q ∧
    (M ∘ obs) =ᵐ[Q] Q[V ∘ rectangularTorusPoint Lx Ly | MeasurableSpace.comap obs inferInstance] := by
  intro Q obs
  let P := fun z => p.density (t,z)
  let R := classicalConditionalMoment Ly P (d t).V
  let μx := volume.restrict (Icc (0 : ℝ) Lx)
  let μy := volume.restrict (Icc (0 : ℝ) Ly)
  let V' := V ∘ rectangularTorusPoint Lx Ly
  let M' := M ∘ obs
  have hp := p.spatial_regular t ht
  have hobs : Measurable obs := (AddCircle.continuous_mk' Lx).measurable.comp measurable_fst
  have hV' : Measurable V' := hV.comp (rectangularTorusPoint_continuous Lx Ly).measurable
  have hM' : Measurable M' := hM.comp hobs
  have hVc : Continuous V' := by
    have H : V' = (d t).V := funext hVe
    rw [H]
    exact (d t).sV.continuous
  have hMc : Continuous M' := by
    have H : M' = R ∘ Prod.fst := funext (fun z => hMe z.1)
    rw [H]
    exact ((classicalConditionalMoment_regular (d t).Lx Ly hy _ _ hp ((d t).sV.of_le (by simp))
      (p.positive t ht) (d t).pV (by rw [perX]; exact p.periodic t ht)
      (by rw [← perY]; exact (d t).per_V)).1.continuous).comp continuous_fst
  have hI (F : ℝ × ℝ → ℝ) (hF : Continuous F) : Integrable F Q := by
    change Integrable F ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (P z)))
    apply (integrable_withDensity_iff_integrable_smul' hp.continuous.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
    simp only [ENNReal.toReal_ofReal (p.positive t ht _).le,smul_eq_mul]
    rw [rectangleMeasure,Measure.prod_restrict]
    exact (hp.continuous.mul hF).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIV := hI V' hVc
  have hIM := hI M' hMc
  refine ⟨hIV,ae_eq_condExp_of_forall_setIntegral_eq hobs.comap_le hIV
    (fun _ _ _ => hIM.integrableOn) ?_ (hM.comp (comap_measurable obs)).stronglyMeasurable.aestronglyMeasurable⟩
  intro S hS _
  obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have hIA (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
      Integrable (fun z => P z*((obs ⁻¹' A).indicator F) z) (μx.prod μy) := by
    have H : Integrable (fun z => P z*F z) (μx.prod μy) := by
      change Integrable _ (rectangleMeasure Lx Ly)
      rw [rectangleMeasure,Measure.prod_restrict]
      exact (hp.continuous.mul hF).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    convert H.indicator (hobs hA) using 1
    funext z
    by_cases hz : z ∈ obs ⁻¹' A <;> simp [hz]
  rw [← integral_indicator (hobs hA),← integral_indicator (hobs hA),
    p.cellLaw_integral t ht _ (hM'.indicator (hobs hA)),p.cellLaw_integral t ht _ (hV'.indicator (hobs hA))]
  change (∫ z, P z*((obs ⁻¹' A).indicator M') z ∂μx.prod μy) =
    ∫ z, P z*((obs ⁻¹' A).indicator V') z ∂μx.prod μy
  rw [integral_prod _ (hIA M' hMc),integral_prod _ (hIA V' hVc)]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  by_cases hx : (x : AddCircle Lx) ∈ A
  · have hh (y : ℝ) : (x,y) ∈ obs ⁻¹' A := hx
    simp only [indicator_of_mem (hh _)]
    simp_rw [show ∀ y, M' (x,y) = R x from fun _ => hMe x,show ∀ y, V' (x,y) = (d t).V (x,y) from
      fun y => hVe (x,y)]
    rw [integral_mul_const]
    have hq : 0 < marginal Ly P x := by
      have hc : Continuous (fun y : ℝ => P (x,y)) := hp.continuous.comp (continuous_const.prodMk continuous_id)
      simpa only [marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.le] using
        positive_period_integral (fun y => P (x,y)) Ly hy hc (fun y => p.positive t ht (x,y))
    change marginal Ly P x * R x = _
    rw [mul_comm,show R x = marginal Ly (fun z => (d t).V z*P z) x/marginal Ly P x from rfl,
      div_mul_cancel₀ _ hq.ne']
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  · have hh (y : ℝ) : (x,y) ∉ obs ⁻¹' A := hx
    simp only [indicator_of_notMem (hh _),mul_zero]

end LSV.ClassicalCalibratedPeriodicSolution
