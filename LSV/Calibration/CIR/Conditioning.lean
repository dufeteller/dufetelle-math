/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MeanLimit
import LSV.Calibration.V5.Conditioning

/-!
# Identify the physical mean as conditional expectation on any realization
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

theorem process_moment
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hlaw : ∀ᵐ t ∂(D.model P).clock, ν.map (Z t) = (D.model P).sliceLaw L.p t) :
    Measurable (Physical.mean L.p) ∧ (∀ tx, 0 < Physical.mean L.p tx) ∧
    ∀ᵐ t ∂(D.model P).clock,
      Integrable (fun ω => (Z t ω).2) ν ∧
      Integrable (fun ω => Physical.mean L.p (t,(Z t ω).1)) ν ∧
      (fun ω => Physical.mean L.p (t,(Z t ω).1)) =ᵐ[ν]
        ν[fun ω => (Z t ω).2 | MeasurableSpace.comap (fun ω => (Z t ω).1) inferInstance] := by
  refine ⟨Physical.mean_measurable L.measurable,Physical.mean_pos L.p,?_⟩
  have hv := L.weighted_density.1
  have ht : ∀ᵐ t ∂(D.model P).clock, t ∈ Icc 0 D.T := ae_restrict_mem measurableSet_Icc
  filter_upwards [hlaw,(D.model P).slice_integrable L.density.1,(D.model P).slice_integrable hv,ht]
    with t he hi hvi ht'
  let v : ℝ × ℝ → ℝ := fun w => w.2
  let m := fun x => Physical.mean L.p (t,x)
  have hvm : Measurable v := measurable_snd
  have hmm : Measurable m := (Physical.mean_measurable L.measurable).comp (measurable_const.prodMk measurable_id)
  have hpm : Measurable (Model.slice L.p t) :=
    L.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hpos : ∀ᵐ w ∂(D.model P).plane, Model.slice L.p t w ≠ 0 → 0 < v w := by
    have hy : ∀ᵐ y ∂(D.model P).factor, y ∈ (Ioi 0) := ae_restrict_mem measurableSet_Ioi
    exact (Measure.quasiMeasurePreserving_snd.ae hy).mono fun _ hw _ => hw
  have hi' : Integrable (fun w => v w * Model.slice L.p t w) (D.model P).plane := hvi
  have hnon : ∀ w, 0 ≤ Model.slice L.p t w := fun _ => L.nonnegative _
  have hiV := Calibration.completedConditionalMoment_law_integrability_of_pos_on_support
    (Model.slice L.p t) v hpm hvm hi hnon hpos hi'
  have hcond := Calibration.completedConditionalMoment_condExp_of_pos_on_support
    (Model.slice L.p t) v hpm hvm hi hnon hpos hi'
  have : IsFiniteMeasure ((D.model P).sliceLaw L.p t) := isFiniteMeasure_withDensity_ofReal hi.2
  have htr := DufetelleMath.MeasureTheory.conditional_expectation_of_observable_law ν
    ((D.model P).sliceLaw L.p t) (Z t) (hZ t) he Prod.fst measurable_fst v m hmm.stronglyMeasurable hiV.1 hcond
  have hvν : Integrable v (ν.map (Z t)) := he.symm ▸ (show Integrable v ((D.model P).sliceLaw L.p t) from hiV.1)
  exact ⟨(integrable_map_measure hvm.aestronglyMeasurable (hZ t).aemeasurable).mp hvν,
    integrable_condExp.congr htr.symm,htr⟩
end Limit

end Sequence

end
end LSV.Calibration.CIR
