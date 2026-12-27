/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedComparison

/-!
# The common solution map and the joint law of inputs and paths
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

theorem Source.canonical (s : Source h L c U) :
    h.Realizes L c (L : Measure _) (natural D L) (fun z => z (origin D)) U id := by
  have hs := s.solution
  have hl : HasLaw id (L : Measure (Paths D.T)) (L : Measure _) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ⟨measurable_id,state_adapted (D.data P) L,ae_of_all _ (fun _ => rfl),hl,
    hs.nonnegative,hs.positive_ae,s.price,s.factor,s.cash,hs.exact measurable_id hl,
    hs.projected,hs.true_price,hs.occupation⟩

theorem SolutionMap.fixed (d : SolutionMap (D := D) L U G) (s : Source h L c U)
    (hb : h.SharedBudget c) (hc : relativeCompletedFiltration ν ℱ = ℱ)
    (hξ : Measurable[ℱ (origin D)] ξ) (hμ : HasLaw ξ (μ : Measure (ℝ × ℝ)) ν)
    (hw : V5.BrownianPair (D.data P) ν ℱ W)
    (r : g.Realizes Q c ν ℱ ξ W X) (e : h.SameMean g) :
    X =ᵐ[ν] fun o => G (ξ o,W o) := by
  have hr := d.realizes s ξ hξ hμ hw
  rw [hc] at hr
  exact hb.compare hc hw r hr e (Filter.EventuallyEq.refl _ _)

theorem SolutionMap.joint_law (d : SolutionMap (D := D) L U G) (s : Source h L c U)
    (hb : h.SharedBudget c) (hc : relativeCompletedFiltration ν ℱ = ℱ)
    (hξ : Measurable[ℱ (origin D)] ξ) (hμ : HasLaw ξ (μ : Measure (ℝ × ℝ)) ν)
    (hw : V5.BrownianPair (D.data P) ν ℱ W)
    (r : g.Realizes Q c ν ℱ ξ W X) (e : h.SameMean g) :
    ν.map (fun o => ((ξ o,W o),X o)) =
      (L : Measure (Paths D.T)).map (fun z => (input D U z,z)) := by
  let A (w : (ℝ × ℝ) × Paths D.T) := (w,G w)
  have ha : Measurable A := measurable_id.prodMk d.borel
  have hz : Measurable (fun o => (ξ o,W o)) := (hξ.mono (ℱ.le _) le_rfl).prodMk hw.borel
  have hi : Measurable (input D U) := s.measurable
  have hp : ν.map (fun o => (ξ o,W o)) = (L : Measure _).map (input D U) :=
    (s.inputs ξ hξ hμ hw).map_eq
  have he := d.fixed s hb hc hξ hμ hw r e
  calc
    _ = ν.map (A ∘ fun o => (ξ o,W o)) :=
      Measure.map_congr (he.mono fun o ho => congrArg (Prod.mk (ξ o,W o)) ho)
    _ = (L : Measure _).map (A ∘ input D U) := by
      rw [← Measure.map_map ha hz, hp, Measure.map_map ha hi]
    _ = _ := Measure.map_congr (d.recovers.symm.mono fun z ho => congrArg (Prod.mk (input D U z)) ho)

end Curve
end Reference
end
end LSV.Calibration.CIR
