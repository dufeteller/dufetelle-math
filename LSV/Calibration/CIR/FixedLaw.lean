/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedInput

/-!
# From comparison to uniqueness in law for every calibrated competitor
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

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


open LSV.Interval (point measurable_point)
open Physical
variable {g k : F.Curve} {Q : ProbabilityMeasure (Paths D.T)} {ξ : Ω → ℝ × ℝ}


variable {G : (ℝ × ℝ) × Paths D.T → Paths D.T}

theorem SolutionMap.path_law (d : SolutionMap (D := D) L U G) (s : Source h L c U)
    (hb : h.SharedBudget c) (hs : g.WeakSolution Q) (e : h.SameMean g) : Q = L := by
  obtain ⟨V,hV⟩ := hs.source c
  let ξ (z : Paths D.T) := z (origin D)
  let m := (Q : Measure (Paths D.T))
  have hc : relativeCompletedFiltration m (natural D Q) = natural D Q :=
    relativeCompletedFiltration_idempotent _ _
  have hx : Measurable[natural D Q (origin D)] ξ :=
    ((state_adapted (D.data P) Q) (origin D)).measurable
  have hm : HasLaw ξ (μ : Measure (ℝ × ℝ)) m :=
    ⟨(ContinuousMap.measurable_eval _).aemeasurable,hs.initial⟩
  have he := d.fixed s hb hc hx hm hV.pair hV.canonical e
  have hr := d.realizes s ξ hx hm hV.pair
  apply Subtype.ext
  exact (Measure.map_id (μ := m)).symm.trans ((Measure.map_congr he).trans hr.law.map_eq)

/-- The same Borel map of the input recovers every calibrated path in
this class. In particular it fixes the joint law, including the drivers. -/
def Determines.{u} (h : F.Curve) (L : ProbabilityMeasure (Paths D.T)) (c : Convention D) : Prop :=
  ∃ (U : Paths D.T → Paths D.T) (G : (ℝ × ℝ) × Paths D.T → Paths D.T),
    h.Source L c U ∧ SolutionMap (D := D) L U G ∧
    (∀ (g : F.Curve) (Q : ProbabilityMeasure (Paths D.T)),
      g.WeakSolution Q → h.SameMean g → Q = L) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
      (ξ : Ω → ℝ × ℝ) (W : Ω → Paths D.T),
      relativeCompletedFiltration ν ℱ = ℱ →
      Measurable[ℱ (origin D)] ξ → HasLaw ξ (μ : Measure (ℝ × ℝ)) ν →
      V5.BrownianPair (D.data P) ν ℱ W →
      ∀ (g : F.Curve) (Q : ProbabilityMeasure (Paths D.T)) (X : Ω → Paths D.T),
        g.Realizes Q c ν ℱ ξ W X → h.SameMean g →
        (X =ᵐ[ν] fun o => G (ξ o,W o)) ∧
        ν.map (fun o => ((ξ o,W o),X o)) =
          (L : Measure (Paths D.T)).map (fun z => (input D U z,z))

theorem determines.{u} (hs : h.WeakSolution L) (hb : h.SharedBudget c)
    (hu : Unique.{0} h L c) : Determines.{u} h L c := by
  obtain ⟨U,s⟩ := hs.source c
  obtain ⟨G,d⟩ := s.decoder hu
  refine ⟨U,G,s,d,fun _ _ hg e => d.path_law s hb hg e,?_⟩
  intro Ω _ ν _ ℱ ξ W hc hx hm hw g Q X hg e
  exact ⟨d.fixed s hb hc hx hm hw hg e,d.joint_law s hb hc hx hm hw hg e⟩

end Curve
end Reference
end
end LSV.Calibration.CIR
