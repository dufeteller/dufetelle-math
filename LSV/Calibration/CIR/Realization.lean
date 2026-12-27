/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Realizes
import LSV.Calibration.CIR.PriceDrivers
import LSV.Calibration.CIR.FactorDrivers
import LSV.Calibration.CIR.TransferredPrice

/-!
# Strong realization on prescribed inputs from uniqueness at a fixed law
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


variable {G : (ℝ × ℝ) × Paths D.T → Paths D.T}

theorem SolutionMap.realizes (g : SolutionMap (D := D) L U G) (s : Source h L c U)
    (ξ : Ω → ℝ × ℝ) (hξ : Measurable[ℱ (origin D)] ξ)
    (hμ : HasLaw ξ (μ : Measure (ℝ × ℝ)) ν)
    (hw : V5.BrownianPair (D.data P) ν ℱ W) :
    Realizes h L c ν (relativeCompletedFiltration ν ℱ) ξ W (fun o => G (ξ o,W o)) := by
  let Z := fun o => (ξ o,W o)
  let X := G ∘ Z
  have hz : Measurable Z := (hξ.mono (ℱ.le _) le_rfl).prodMk hw.borel
  have hx : Measurable X := g.borel.comp hz
  obtain ⟨hl,he,hpast⟩ := canonicalDecoder_pullback D.pos.le (L : Measure (Paths D.T))
    ν ℱ (input D U) s.measurable G g.borel g.recovers g.past Z hz (s.inputs ξ hξ hμ hw) hξ hw.adapted
  obtain ⟨ha,hp,hf,hc⟩ := s.transfer (W := W) (relativeCompletedFiltration_idempotent ν ℱ)
    hx hl hpast hw.first.relativeCompleted hw.second.relativeCompleted
    (he.mono fun _ ho => congrArg Prod.snd ho)
  have hs := s.solution
  refine ⟨hx,ha,he.mono (fun _ ho => congrArg Prod.fst ho),hl,?_,?_,hp,hf,hc,hs.exact hx hl,?_,
    hc.true_price hs hx hl ha,(hs.path_map hx hl).map_eq⟩
  · exact ae_of_ae_map hl.aemeasurable (hl.map_eq.symm ▸ hs.nonnegative)
  · exact ae_of_ae_map hl.aemeasurable (hl.map_eq.symm ▸ hs.positive_ae)
  intro t
  change ν.map ((fun z : Paths D.T => (z t).1) ∘ X) = _
  rw [← Measure.map_map (ContinuousMap.measurable_eval t).fst hx,hl.map_eq]
  exact hs.projected t

def StronglyRealizable.{u} (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) (c : Convention D) :
    Prop :=
  ∃ (U : Paths D.T → Paths D.T) (G : (ℝ × ℝ) × Paths D.T → Paths D.T),
    Source h L c U ∧ SolutionMap (D := D) L U G ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
      (ξ : Ω → ℝ × ℝ) (W : Ω → Paths D.T),
      Measurable[ℱ (origin D)] ξ → HasLaw ξ (μ : Measure (ℝ × ℝ)) ν →
      V5.BrownianPair (D.data P) ν ℱ W →
      Realizes h L c ν (relativeCompletedFiltration ν ℱ) ξ W (fun o => G (ξ o,W o))

theorem WeakSolution.source (hs : h.WeakSolution L) (c : Convention D) :
    ∃ U, h.Source L c U := by
  obtain ⟨S⟩ := hs.sde
  cases c with
  | price ht =>
    obtain ⟨V,hV,_⟩ := S.price_first hs ht
    exact ⟨V,hV⟩
  | factor =>
    obtain ⟨V,hV,_⟩ := S.factor_first hs
    exact ⟨V,hV⟩

theorem WeakSolution.realization.{u} (hs : h.WeakSolution L)
    (hu : Unique.{0} h L c) : StronglyRealizable.{u} h L c := by
  obtain ⟨U,hU⟩ := hs.source c
  obtain ⟨G,hG⟩ := hU.decoder hu
  refine ⟨U,G,hU,hG,?_⟩
  intro Ω _ ν _ ℱ ξ W hξ hμ hw
  exact hG.realizes hU ξ hξ hμ hw

end Limit

end Sequence

end
end LSV.Calibration.CIR
