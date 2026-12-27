/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointTwoDriverRealization
import LSV.StrongExistence.BrownianProductMartingale

/-! Uniqueness of the path law of the specified planar equation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option maxHeartbeats 3700000 in
/-- Pathwise uniqueness for the specified equation identifies path laws on
different probability bases with the same initial joint distribution. -/
theorem twoDriver_path_law_unique_of_local_one_sided
    (p f : TwoDriverScalarCoefficients) (hreg : PlanarLocalOneSidedBounds d.T p f)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ℱ' : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω'))
    (X W : Ω → VectorPath d.T) (Y V : Ω' → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hY : ∀ t, Measurable[ℱ' t] (fun w => Y w t))
    (hW₁ : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hW₂ : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hV₁ : FiniteHorizonBrownian d.T hT.le ν ℱ' (fun t w => (V w t).1))
    (hV₂ : FiniteHorizonBrownian d.T hT.le ν ℱ' (fun t w => (V w t).2))
    (hWinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hVinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ' s) (MeasurableSpace.comap (fun w => V w t-V w s) inferInstance) ν ∧
        HasLaw (fun w => V w t-V w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hXp : d.HasTwoDriverCoordinate hT.le p Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYp : d.HasTwoDriverCoordinate hT.le p Prod.fst ν ℱ' Y (fun t w => (V w t).1) (fun t w => (V w t).2))
    (hYf : d.HasTwoDriverCoordinate hT.le f Prod.snd ν ℱ' Y (fun t w => (V w t).1) (fun t w => (V w t).2))
    (hinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => Y w ⟨0,le_rfl,hT.le⟩) μ ν) :
    IdentDistrib X Y μ ν := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let Z := fun w => (X w t₀,W w)
  have hw (t : Icc (0 : ℝ) d.T) : Measurable[ℱ t] (fun w => W w t) :=
    (hW₁.stronglyAdapted t).measurable.prodMk (hW₂.stronglyAdapted t).measurable
  have hv (t : Icc (0 : ℝ) d.T) : Measurable[ℱ' t] (fun w => V w t) :=
    (hV₁.stronglyAdapted t).measurable.prodMk (hV₂.stronglyAdapted t).measurable
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 (fun t => (hY t).mono (ℱ'.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t => (hw t).mono (ℱ.le t) le_rfl)
  have hVm : Measurable V := ContinuousMap.measurable_iff_eval.2 (fun t => (hv t).mono (ℱ'.le t) le_rfl)
  have hZm : Measurable Z := ((hX t₀).mono (ℱ.le t₀) le_rfl).prodMk hWm
  obtain ⟨G,hG,hπ,hi,hpast,hp,hf⟩ := d.twoDriver_strong_realization_of_local_one_sided (hT := hT)
    p f ν ℱ' Y V hY hV₁ hV₂ (fun s t hst => (hVinc s t hst).1)
    (fun s t hst => (hVinc s t hst).2) hYp hYf hreg μ ℱ Z hZm (hX t₀) hw
    (fun s t hst => (hWinc s t hst).1) hinit.symm (fun s t hst => (hWinc s t hst).2) hW₁ hW₂
  let ℱc := relativeCompletedFiltration μ ℱ
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (hX t).stronglyMeasurable
  have hYa : StronglyAdapted ℱc (fun t w => G (Z w) t) :=
    fun t => (((jointFactor_state_eval_measurable t).mono (le_relativeCompletedFiltration _ _ t) le_rfl).comp
      (hpast t)).stronglyMeasurable
  have hw₁ (w : Ω) : Continuous (fun t => (W w t).1) := continuous_fst.comp (W w).continuous
  have hw₂ (w : Ω) : Continuous (fun t => (W w t).2) := continuous_snd.comp (W w).continuous
  have hprod := brownian_product_martingale_of_vector_increments μ ℱ
    (fun t w => (W w t).1) (fun t w => (W w t).2) hW₁ hW₂ hWinc
  have hprod' := martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hprod
  have he : X =ᵐ[μ] (G ∘ Z) := planar_pathwise_unique_of_local_one_sided (hT := hT)
    (relativeCompletedFiltration_idempotent μ ℱ) p f hreg X (G ∘ Z)
    (fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t)) hYa _ _ hW₁.relativeCompleted
    hW₂.relativeCompleted hw₁ hw₂ hprod' (hXp.relativeCompleted (hT := hT) hXa hW₁ hW₂ hw₁ hw₂)
    hp (hXf.relativeCompleted (hT := hT) hXa hW₁ hW₂ hw₁ hw₂) hf
    (hi.mono (fun _ hz => (congrArg Prod.fst hz).symm))
  refine ⟨hXm.aemeasurable,hYm.aemeasurable,?_⟩
  have hm := congrArg (Measure.map (Prod.fst : JointFactorPaths d.T → VectorPath d.T)) hπ.map_eq
  change (μ.map (fun w => (G (Z w),W w))).map Prod.fst =
    (ν.map (fun w => (Y w,V w))).map Prod.fst at hm
  calc
    μ.map X = μ.map (G ∘ Z) := Measure.map_congr he
    _ = (μ.map (fun w => (G (Z w),W w))).map Prod.fst :=
      (Measure.map_map measurable_fst ((hG.comp hZm).prodMk hWm)).symm
    _ = (ν.map (fun w => (Y w,V w))).map Prod.fst := hm
    _ = ν.map Y := Measure.map_map measurable_fst (hYm.prodMk hVm)

end LSV.OriginalLSVCoefficientValues
