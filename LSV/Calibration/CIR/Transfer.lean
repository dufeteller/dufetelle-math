/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceRows
import LSV.Calibration.V5.Transfer

/-!
# Transferring the three two-driver equations along a past-measurable copy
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

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}

theorem Source.measurable (s : Source h L c U) : Measurable ((D.data P).input U) :=
  (ContinuousMap.measurable_eval _).prodMk s.pair.borel

theorem Source.transfer (s : Source h L c U)
    (hc : relativeCompletedFiltration ν ℱ = ℱ) (hx : Measurable X)
    (hl : HasLaw X (L : Measure (Paths D.T)) ν)
    (ha : ∀ t, Measurable[ℱ t,natural D L t] X)
    (h₁ : FiniteHorizonBrownian D.T D.pos.le ν ℱ (fun t o => (W o t).1))
    (h₂ : FiniteHorizonBrownian D.T D.pos.le ν ℱ (fun t o => (W o t).2))
    (he : ∀ᵐ o ∂ν, U (X o) = W o) :
    StronglyAdapted ℱ (fun t o => X o t) ∧ h.DrivenPrice c ν ℱ X W ∧
      DrivenFactor c P ν ℱ X W ∧ h.DrivenCash c ν ℱ X W := by
  have he₁ : ∀ᵐ o ∂ν, ∀ t, (U (X o) t).1 = (W o t).1 :=
    he.mono fun _ hz t => by rw [hz]
  have he₂ : ∀ᵐ o ∂ν, ∀ t, (U (X o) t).2 = (W o t).2 :=
    he.mono fun _ hz t => by rw [hz]
  have hXa : StronglyAdapted (natural D L) (fun t (z : Paths D.T) => id z t) := (state_adapted (D.data P) L)
  have hu := s.pair.first.stronglyAdapted
  have hv := s.pair.second.stronglyAdapted
  have huc (z : Paths D.T) := continuous_fst.comp (U z).continuous
  have hvc (z : Paths D.T) := continuous_snd.comp (U z).continuous
  have hwc (o : Ω) := continuous_fst.comp (W o).continuous
  have hzc (o : Ω) := continuous_snd.comp (W o).continuous
  have hrow (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
      (hs : (pathHorizon D.T).HasTwoDriverCoordinate D.pos.le c i
        (L : Measure _) (natural D L) id (fun t z => (U z t).1) (fun t z => (U z t).2)) :=
    HasTwoDriverCoordinate.pullback (d := pathHorizon D.T) (hT := D.pos) (X := id)
      (μ := (L : Measure (Paths D.T))) ν ℱ hc hXa hu hv huc hvc hs X hx hl ha
      h₁ h₂ hwc hzc he₁ he₂
  refine ⟨fun t => (((state_adapted (D.data P) L) t).measurable.comp (ha t)).stronglyMeasurable,
    hrow _ _ s.price,hrow _ _ s.factor,hrow _ _ s.cash⟩

theorem Source.inputs (s : Source h L c U)
    (ξ : Ω → ℝ × ℝ) (hξ : Measurable[ℱ (origin D)] ξ)
    (hμ : HasLaw ξ (μ : Measure (ℝ × ℝ)) ν) (hw : V5.BrownianPair (D.data P) ν ℱ W) :
    HasLaw (fun o => (ξ o,W o)) ((L : Measure (Paths D.T)).map ((D.data P).input U)) ν := by
  have h₀ : IdentDistrib (fun z : Paths D.T => z (origin D)) ξ (L : Measure _) ν :=
    ⟨(ContinuousMap.measurable_eval _).aemeasurable,hμ.aemeasurable,s.solution.initial.trans hμ.map_eq.symm⟩
  have he := vector_brownian_input_identDistrib D.pos.le (L : Measure (Paths D.T)) ν
    (natural D L) ℱ _ ξ ((state_adapted (D.data P) L) (origin D)).measurable hξ h₀ U W
    s.pair.adapted hw.adapted s.pair.zero hw.zero s.pair.independent hw.independent
    (fun t u htu => ⟨(s.pair.increments t u htu).aemeasurable,(hw.increments t u htu).aemeasurable,
      (s.pair.increments t u htu).map_eq.trans (hw.increments t u htu).map_eq.symm⟩)
  exact ⟨he.aemeasurable_snd,he.map_eq.symm⟩

def Unique.{u} (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) (c : Convention D) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
    (W X Y : Ω → Paths D.T), relativeCompletedFiltration ν ℱ = ℱ →
    V5.BrownianPair (D.data P) ν ℱ W → Measurable X → Measurable Y →
    HasLaw X (L : Measure (Paths D.T)) ν → HasLaw Y (L : Measure (Paths D.T)) ν →
    StronglyAdapted ℱ (fun t o => X o t) → StronglyAdapted ℱ (fun t o => Y o t) →
    DrivenFactor c P ν ℱ X W → DrivenFactor c P ν ℱ Y W →
    h.DrivenCash c ν ℱ X W → h.DrivenCash c ν ℱ Y W →
    (∀ᵐ o ∂ν, X o (origin D) = Y o (origin D)) → X =ᵐ[ν] Y

end Limit

end Sequence

end
end LSV.Calibration.CIR
