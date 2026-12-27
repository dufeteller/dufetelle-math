/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarPathMarginalCurve
import LSV.StrongExistence.ScalarForwardUniqueness
import LSV.StrongExistence.ScalarMaximumComparison

/-! The forward equation of a pointwise maximum implies uniqueness of
the original continuous paths. The two paths live on the same space. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV

/-- Law of a measurable continuous path process at a clamped time. -/
noncomputable def scalarProcessMarginal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    {X : Ω → C(Icc (0 : ℝ) T,ℝ)} (_hX : Measurable X) (t : ℝ) : ProbabilityMeasure ℝ :=
  scalarPathMarginal T hT (ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω) X) t

theorem scalarProcessMarginal_continuous {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    {X : Ω → C(Icc (0 : ℝ) T,ℝ)} (hX : Measurable X) :
    Continuous (scalarProcessMarginal μ hT hX) :=
  scalarPathMarginal_continuous T hT _

theorem scalarProcessMarginal_toMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    {X : Ω → C(Icc (0 : ℝ) T,ℝ)} (hX : Measurable X) (t : ℝ) :
    (scalarProcessMarginal μ hT hX t : Measure ℝ) =
      μ.map (fun ω => X ω (scalarTimeClamp T hT t)) := by
  change Measure.map (fun p : C(Icc (0 : ℝ) T,ℝ) => p (scalarTimeClamp T hT t))
    (Measure.map X μ) = _
  exact Measure.map_map (ContinuousMap.measurable_eval _) hX

/-- Form the maximum as a single measurable continuous path. -/
def scalarMaximumPath {Ω : Type*} {T : ℝ}
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (ω : Ω) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => max (X ω t) (Y ω t), (X ω).continuous.max (Y ω).continuous⟩

theorem scalarMaximumPath_measurable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {X Y : Ω → C(Icc (0 : ℝ) T,ℝ)} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (scalarMaximumPath X Y) :=
  ContinuousMap.measurable_iff_eval.mpr (fun t =>
    ((ContinuousMap.measurable_eval t).comp hX).max ((ContinuousMap.measurable_eval t).comp hY))

/-- Once the maximum has the same generator, forward uniqueness gives
indistinguishability without an assumption about the initial moments. -/
theorem scalar_paths_ae_eq_of_maximum_forward_equation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T amin amax B : ℝ} (hT : 0 < T) (hmin : 0 < amin)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (hzero : ∀ᵐ ω ∂μ, X ω ⟨0,le_rfl,hT.le⟩ = Y ω ⟨0,le_rfl,hT.le⟩)
    (heqX : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hX) a b T)
    (heqY : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hY) a b T)
    (heqM : HasScalarWeakEquationWithDrift
      (scalarProcessMarginal μ hT.le (scalarMaximumPath_measurable hX hY)) a b T) :
    X =ᵐ[μ] Y := by
  let hM := scalarMaximumPath_measurable hX hY
  let Q := scalarProcessMarginal μ hT.le hX
  let R := scalarProcessMarginal μ hT.le hY
  let M := scalarProcessMarginal μ hT.le hM
  have hclamp (t : Icc (0 : ℝ) T) : scalarTimeClamp T hT.le t.1 = t :=
    Subtype.ext (scalarTimeClamp_value T hT.le t.1 t.property)
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hx0 : Q 0 = M 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    change (scalarProcessMarginal μ hT.le hX t₀.1 : Measure ℝ) =
      (scalarProcessMarginal μ hT.le hM t₀.1 : Measure ℝ)
    rw [scalarProcessMarginal_toMeasure,scalarProcessMarginal_toMeasure,hclamp t₀]
    apply Measure.map_congr
    exact hzero.mono (fun ω hz => (max_eq_left hz.ge).symm)
  have hy0 : R 0 = M 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    change (scalarProcessMarginal μ hT.le hY t₀.1 : Measure ℝ) =
      (scalarProcessMarginal μ hT.le hM t₀.1 : Measure ℝ)
    rw [scalarProcessMarginal_toMeasure,scalarProcessMarginal_toMeasure,hclamp t₀]
    apply Measure.map_congr
    exact hzero.mono (fun ω hz => (max_eq_right hz.le).symm)
  have hx := scalar_fokkerPlanck_with_drift_probability_curve_unique Q M
    (scalarProcessMarginal_continuous μ hT.le hX) (scalarProcessMarginal_continuous μ hT.le hM)
    a b ha hb hT hmin hAB heqX heqM hx0
  have hy := scalar_fokkerPlanck_with_drift_probability_curve_unique R M
    (scalarProcessMarginal_continuous μ hT.le hY) (scalarProcessMarginal_continuous μ hT.le hM)
    a b ha hb hT hmin hAB heqY heqM hy0
  apply continuous_paths_ae_eq_of_maximum_marginals μ X Y
  · intro t
    refine ⟨((ContinuousMap.measurable_eval t).comp hX).aemeasurable,
      ((ContinuousMap.measurable_eval t).comp hM).aemeasurable,?_⟩
    have hh := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) (hx t.1 t.property)
    change (scalarProcessMarginal μ hT.le hX t.1 : Measure ℝ) =
      (scalarProcessMarginal μ hT.le hM t.1 : Measure ℝ) at hh
    rwa [scalarProcessMarginal_toMeasure,scalarProcessMarginal_toMeasure,hclamp t] at hh
  · intro t
    refine ⟨((ContinuousMap.measurable_eval t).comp hY).aemeasurable,
      ((ContinuousMap.measurable_eval t).comp hM).aemeasurable,?_⟩
    have hh := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) (hy t.1 t.property)
    change (scalarProcessMarginal μ hT.le hY t.1 : Measure ℝ) =
      (scalarProcessMarginal μ hT.le hM t.1 : Measure ℝ) at hh
    rwa [scalarProcessMarginal_toMeasure,scalarProcessMarginal_toMeasure,hclamp t] at hh

end LSV
