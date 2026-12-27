/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalStrongLaw
import LSV.StrongExistence.PeriodicNormalizedLaw
import LSV.StrongExistence.Proposition1513General

/-! The density uniqueness of Proposition 15.13 identifies the actual
one-time laws of stochastic solutions with continuous periodic paths. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction

noncomputable section

namespace LSV

/-- Normalize the physical periods to one. -/
def normalizePhysicalTorusPoint {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    (z : AddCircle Lx × AddCircle Ly) : UnitAddTorus (Fin 2) :=
  ![(AddCircle.homeomorphAddCircle (1 : ℝ) Lx one_ne_zero hx).symm z.1,
    (AddCircle.homeomorphAddCircle (1 : ℝ) Ly one_ne_zero hy).symm z.2]

theorem normalizePhysicalTorusPoint_continuous {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) :
    Continuous (normalizePhysicalTorusPoint hx hy) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.homeomorphAddCircle (1 : ℝ) Lx one_ne_zero hx).symm.continuous.comp continuous_fst
  · exact (AddCircle.homeomorphAddCircle (1 : ℝ) Ly one_ne_zero hy).symm.continuous.comp continuous_snd

theorem normalizePhysicalTorusPoint_quotient {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (z : ℝ × ℝ) :
    normalizePhysicalTorusPoint hx hy (rectangularTorusPoint Lx Ly z) = normalizedTorusPoint Lx Ly z := by
  ext i : 1
  fin_cases i
  · change (AddCircle.homeomorphAddCircle (1 : ℝ) Lx one_ne_zero hx).symm (z.1 : AddCircle Lx) =
      (z.1/Lx : ℝ)
    rw [AddCircle.homeomorphAddCircle_symm_apply_mk, mul_one,div_eq_mul_inv]
  · change (AddCircle.homeomorphAddCircle (1 : ℝ) Ly one_ne_zero hy).symm (z.2 : AddCircle Ly) =
      (z.2/Ly : ℝ)
    rw [AddCircle.homeomorphAddCircle_symm_apply_mk, mul_one,div_eq_mul_inv]

theorem physicalTorusPoint_normalize {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    (z : AddCircle Lx × AddCircle Ly) :
    physicalTorusPoint Lx Ly hx hy (normalizePhysicalTorusPoint hx hy z) = z :=
  Prod.ext (Homeomorph.apply_symm_apply _ _) (Homeomorph.apply_symm_apply _ _)

theorem map_normalizePhysicalTorusPoint_inverse
    {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) (Z : Ω → AddCircle Lx × AddCircle Ly)
    (hZ : Measurable Z) :
    (m.map (normalizePhysicalTorusPoint hx hy ∘ Z)).map (physicalTorusPoint Lx Ly hx hy) = m.map Z := by
  rw [Measure.map_map (physicalTorusPoint_continuous Lx Ly hx hy).measurable
    ((normalizePhysicalTorusPoint_continuous hx hy).measurable.comp hZ)]
  exact congrArg (Measure.map · m) (funext (fun z => physicalTorusPoint_normalize hx hy (Z z)))

section PathTimeLaw

variable {T : ℝ} {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  (g : E → F) (hg : Continuous g)
  (X : Ω → C(Icc (0 : ℝ) T,E)) (hX : Measurable X) (hT : 0 ≤ T)

include hg hX in
/-- The actual one-time law of an observed continuous path. -/
def observedPathTimeLaw (s : ℝ) : ProbabilityMeasure F :=
  ⟨μ.map (fun w => g (X w (scalarTimeClamp T hT s))),
    (Measure.isProbabilityMeasure_map_iff ((hg.measurable.comp
      ((ContinuousMap.measurable_eval _).comp hX)).aemeasurable)).2 inferInstance⟩

/-- Bounded convergence for the observed time law. -/
theorem observedPathTimeLaw_continuous : Continuous (observedPathTimeLaw μ g hg X hX hT) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have he (s : ℝ) : (∫ x, f x ∂(observedPathTimeLaw μ g hg X hX hT s : Measure _)) =
      ∫ w, f (g (X w (scalarTimeClamp T hT s))) ∂μ := by
    exact integral_map_of_stronglyMeasurable
      (hg.measurable.comp ((ContinuousMap.measurable_eval _).comp hX)) f.continuous.stronglyMeasurable
  simp_rw [he]
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro s
    exact (f.continuous.measurable.comp (hg.measurable.comp
      ((ContinuousMap.measurable_eval _).comp hX))).aestronglyMeasurable
  · intro s
    exact ae_of_all _ (fun w => f.norm_coe_le_norm _)
  · exact integrable_const _
  · exact ae_of_all _ (fun w => f.continuous.comp (hg.comp ((X w).continuous.comp
      (scalarTimeClamp T hT).continuous)))

end PathTimeLaw

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}

/-- The density comparison in Proposition 15.13 identifies physical
one-time laws of continuous processes, including at the endpoints. -/
theorem comparator_time_laws_of_entropy
    (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hAd : p₁.HasOwnConditionalEntropyBound d p₀)
    (hw : let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
      TestsPeriodicForward T Lx Ly p₁.density p₀
        (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) q)))
    (hinit : p₀ =ᵐ[rectangleMeasure Lx Ly] fun z => p₂.density (0,z))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : Ω → C(Icc (0 : ℝ) T,AddCircle Lx × AddCircle Ly))
    (Y : Ω' → C(Icc (0 : ℝ) T,AddCircle Lx × AddCircle Ly))
    (hX : Measurable X) (hY : Measurable Y)
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      μ.map (fun w => X w (scalarTimeClamp T hT.le t)) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁.density (t,z)))).map (rectangularTorusPoint Lx Ly) ∧
      ν.map (fun w => Y w (scalarTimeClamp T hT.le t)) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂.density (t,z)))).map (rectangularTorusPoint Lx Ly)) :
    ∀ t : Icc (0 : ℝ) T, IdentDistrib (fun w => X w t) (fun w => Y w t) μ ν := by
  let g := normalizePhysicalTorusPoint hx.ne' hy.ne'
  have hg : Continuous g := normalizePhysicalTorusPoint_continuous hx.ne' hy.ne'
  let Q := observedPathTimeLaw μ g hg X hX hT.le
  let R := observedPathTimeLaw ν g hg Y hY hT.le
  have hQ := observedPathTimeLaw_continuous μ g hg X hX hT.le
  have hR := observedPathTimeLaw_continuous ν g hg Y hY hT.le
  have hπ := (rectangularTorusPoint_continuous Lx Ly).measurable
  have hm (F : ℝ × ℝ → ℝ) (m : Measure (AddCircle Lx × AddCircle Ly))
      (h : m = ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (F z))).map
        (rectangularTorusPoint Lx Ly)) :
      m.map g = ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (F z))).map
        (normalizedTorusPoint Lx Ly) := by
    rw [h,Measure.map_map hg.measurable hπ]
    exact congrArg (Measure.map · _) (funext (normalizePhysicalTorusPoint_quotient hx.ne' hy.ne'))
  have hQR : ∀ᵐ t ∂activeTimeMeasure T,
      (Q t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁.density (t,z)))).map (normalizedTorusPoint Lx Ly) ∧
      (R t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂.density (t,z)))).map (normalizedTorusPoint Lx Ly) := by
    filter_upwards [hμ] with t ht
    let Xt := fun w => X w (scalarTimeClamp T hT.le t)
    let Yt := fun w => Y w (scalarTimeClamp T hT.le t)
    have hXt : Measurable Xt := (ContinuousMap.measurable_eval _).comp hX
    have hYt : Measurable Yt := (ContinuousMap.measurable_eval _).comp hY
    constructor
    · change μ.map (g ∘ Xt) = _
      exact (Measure.map_map hg.measurable hXt).symm.trans (hm _ _ ht.1)
    · change ν.map (g ∘ Yt) = _
      exact (Measure.map_map hg.measurable hYt).symm.trans (hm _ _ ht.2)
  obtain ⟨_,he⟩ := DufetelleMath.MathematicalFinance.periodic_calibrated_weak_strong_uniqueness p₂ p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ hρstar ha hv hρ p₀ i₀ hAd hw hinit Q R hQ.continuousOn hR.continuousOn hQR
  let f := physicalTorusPoint Lx Ly hx.ne' hy.ne'
  apply periodic_time_laws_of_normalized_law_equality hx.ne' hy.ne' μ ν X Y hX hY Q R ?_ ?_ he
  · intro t
    change (μ.map (g ∘ fun w => X w (scalarTimeClamp T hT.le t.val))).map f = _
    have ht : scalarTimeClamp T hT.le t.val = t := Subtype.ext (scalarTimeClamp_value T hT.le t.val t.2)
    rw [ht]
    exact map_normalizePhysicalTorusPoint_inverse hx.ne' hy.ne' μ _ ((ContinuousMap.measurable_eval t).comp hX)
  · intro t
    change (ν.map (g ∘ fun w => Y w (scalarTimeClamp T hT.le t.val))).map f = _
    have ht : scalarTimeClamp T hT.le t.val = t := Subtype.ext (scalarTimeClamp_value T hT.le t.val t.2)
    rw [ht]
    exact map_normalizePhysicalTorusPoint_inverse hx.ne' hy.ne' ν _ ((ContinuousMap.measurable_eval t).comp hY)

end ClassicalCalibratedPeriodicSolution
end LSV
