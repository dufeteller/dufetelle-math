/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FactorDrivers

/-!
# Transport of both original driver equations through a causal path map
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (Point Cylinder integral_version martingale_completed)
open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
namespace FactorDrivers
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}

variable {U : Paths d.T → Paths d.T}

theorem Source.measurable (s : Source S U) : Measurable (d.input U) :=
  (ContinuousMap.measurable_eval _).prodMk s.pair.borel

theorem Source.transfer (s : Source S U)
    (hc : relativeCompletedFiltration ν ℱ = ℱ) (hx : Measurable X)
    (hl : HasLaw X (S.law : Measure (Paths d.T)) ν)
    (ha : ∀ t, Measurable[ℱ t,natural d S.law t] X)
    (h₁ : FiniteHorizonBrownian d.T d.T_pos.le ν ℱ (fun t o => (W o t).1))
    (h₂ : FiniteHorizonBrownian d.T d.T_pos.le ν ℱ (fun t o => (W o t).2))
    (he : ∀ᵐ o ∂ν, U (X o) = W o) :
    StronglyAdapted ℱ (fun t o => X o t) ∧ LogEquation S ν ℱ X W ∧
      Driven S ν ℱ X W := by
  have he₁ : ∀ᵐ o ∂ν, ∀ t, (U (X o) t).1 = (W o t).1 :=
    he.mono fun _ hz t => by rw [hz]
  have he₂ : ∀ᵐ o ∂ν, ∀ t, (U (X o) t).2 = (W o t).2 :=
    he.mono fun _ hz t => by rw [hz]
  have hXa : StronglyAdapted (natural d S.law) (fun t (z : Paths d.T) => id z t) := S.sde.adapted
  have hu := s.pair.first.stronglyAdapted
  have hv := s.pair.second.stronglyAdapted
  have huc (z : Paths d.T) := continuous_fst.comp (U z).continuous
  have hvc (z : Paths d.T) := continuous_snd.comp (U z).continuous
  have hwc (o : Ω) := continuous_fst.comp (W o).continuous
  have hzc (o : Ω) := continuous_snd.comp (W o).continuous
  have hrow (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
      (hs : (pathHorizon d.T).HasTwoDriverCoordinate d.T_pos.le c i
        (S.law : Measure _) (natural d S.law) id (fun t z => (U z t).1) (fun t z => (U z t).2)) :=
    HasTwoDriverCoordinate.pullback (d := pathHorizon d.T) (hT := d.T_pos) (X := id)
      (μ := (S.law : Measure (Paths d.T))) ν ℱ hc hXa hu hv huc hvc hs X hx hl ha
      h₁ h₂ hwc hzc he₁ he₂
  exact ⟨fun t => ((S.sde.adapted t).measurable.comp (ha t)).stronglyMeasurable,
    hrow _ _ s.price,
    HasSpecifiedFactorFirstEquations.pullback (d := pathHorizon d.T) (hT := d.T_pos)
      (coefficients S) S.law.toMeasure ν ℱ hc _ _ hu hv huc hvc s.driven X hx hl ha
      _ _ h₁ h₂ hwc hzc he₁ he₂⟩

end FactorDrivers


end
end LSV.Calibration.V5
