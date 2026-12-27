/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalvesTheorem
import LSV.Calibration.V5.ReciprocalRegularity

/-!
# Density and both local Sobolev estimates for the calibrated three-halves law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace LSV.Calibration.V5
noncomputable section


open ProbabilityTheory OriginalLSVCoefficientValues LSV.Interval.Clock
open LSV.Interval (pathHorizon)
namespace CIRLoading

variable {H : Inputs} {O : Orders H} {B : Bounds O.potential (directions H)}
  {A : Target (data H)} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {S : Solution A B μ Q}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) H.T) (inferInstance : MeasurableSpace Ω)}
  {X W : Ω → Paths H.T} {ξ : Ω → ℝ × ℝ}

open LSV.Interval (Point)
open Change

/-- Occupation density in the new coordinates, with zero extension. -/
def density3 (S : Solution A B μ Q) (z : Point) :=
  H.g₂^2/z.2.2^2 * (data H).scalarModel.extended S.p
    (z.1,z.2.1,reciprocal H.g₂ z.2.2)

def observe3 (H : Inputs) (X : Ω → Paths H.T) (z : ℝ × Ω) : Point :=
  let v := X z.2 (scalarTimeClamp H.T H.pos.le z.1)
  (z.1,v.1,reciprocal H.g₂ v.2)

theorem occupation3 (S : Solution A B μ Q) (hz : H.g₁ = 0)
    (hx : Measurable X) (hl : HasLaw X S.law.toMeasure ν) :
    ((data H).scalarModel.clock.prod ν).map (observe3 H X) =
      (data H).scalarModel.ambient.withDensity (fun z => ENNReal.ofReal (density3 S z)) := by
  let d := data H
  have hp := d.scalarModel.extended_measurable S.equation.measurable
  have he := ((S.path_map hx hl).map_eq).trans
    (d.scalarModel.occupation_extended S.equation.measurable)
  change (d.scalarModel.clock.prod ν).map (space (pure hz) ∘ d.observe X) = _
  erw [← Measure.map_map (space (pure hz)).measurable (d.observe_measurable hx),he]
  exact push (κ := d.scalarModel.clock) (pure hz) hp

theorem regular3 (S : Solution A B μ Q) (hz : H.g₁ = 0) {δ r : ℝ}
    (hδ : 0 < δ) (hr : B.Allows r) :
    LocalSobolev ((data H).scalarModel.late δ) r (density3 S) := by
  have hm := (data H).scalarModel.extended_measurable S.equation.measurable
  obtain ⟨_,h⟩ := S.equation.limit
  exact transport (pure hz) hr.1 hm (h.strong_late hδ).1
    ((data H).scalarModel.extended_nonnegative S.equation.nonnegative) (S.regular hδ hr)

theorem canonical3 (S : Solution A B μ Q) (hz : H.g₁ = 0) :
    ((data H).scalarModel.clock.prod S.law.toMeasure).map (observe3 H id) =
      (data H).scalarModel.ambient.withDensity (fun z => ENNReal.ofReal (density3 S z)) ∧
    ∀ δ r : ℝ, 0 < δ → B.Allows r →
      LocalSobolev ((data H).scalarModel.late δ) r (density3 S) := by
  refine ⟨?_,fun _ _ hδ hr => regular3 S hz hδ hr⟩
  let d := data H
  have hp := d.scalarModel.extended_measurable S.equation.measurable
  change (d.scalarModel.clock.prod S.law.toMeasure).map
    (space (pure hz) ∘ Equation.PathLaw.sample d) = _
  erw [← Measure.map_map (space (pure hz)).measurable (Equation.PathLaw.sample_measurable d),
    S.density]
  exact push (κ := d.scalarModel.clock) (pure hz) hp

end CIRLoading

end
end LSV.Calibration.V5
