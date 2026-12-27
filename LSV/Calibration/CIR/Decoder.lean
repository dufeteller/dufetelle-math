/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Transfer

/-!
# Diagonal coupling and a measurable solution map for each convention
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

def input (D : Market) (U : Paths D.T → Paths D.T) (z : Paths D.T) :=
  (z (origin D),U z)

theorem Source.diagonal (s : Source h L c U) (hu : Unique.{0} h L c) :
    let m := (L : Measure (Paths D.T))
    let I := input D U
    ∀ᵐ w ∂duplicateLaw (m.map I) (condDistrib id I m), w.2.1 = w.2.2 := by
  intro m I
  let R := duplicateLaw (m.map I) (condDistrib id I m)
  let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) D.T)
  let V := fun w : CoupledVectorPaths (ℝ × ℝ) D.T => w.1.2
  have hI : Measurable I := s.measurable
  let : IsProbabilityMeasure (m.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R duplicateLaw; infer_instance
  have hc : relativeCompletedFiltration R 𝒢 = 𝒢 := relativeCompletedFiltration_idempotent R _
  have h₀ : Measurable[natural D L (origin D)] (fun z => (I z).1) :=
    ((state_adapted (D.data P) L) _).measurable
  obtain ⟨hb,hv,hind,he⟩ :=
    canonicalCoupling_common_brownian D.pos.le m I hI h₀ s.pair.first s.pair.second s.pair.independent
  have hw : V5.BrownianPair (D.data P) R 𝒢 V := ⟨hb,hv,hind,fun t u htu =>
    canonicalCoupling_common_increment_hasLaw m I hI t u _ (s.pair.increments t u htu)⟩
  obtain ⟨hl,hr,_⟩ := canonical_duplicate_projections m I hI
  have hx : Measurable (fun w : CoupledVectorPaths (ℝ × ℝ) D.T => w.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun w : CoupledVectorPaths (ℝ × ℝ) D.T => w.2.2) :=
    measurable_snd.comp measurable_snd
  obtain ⟨hxa,_,hxf,hxp⟩ := s.transfer (W := V) hc hx hl
    (fun t => (canonicalCoupling_projections_adapted m I hI t).1) hb hv
    (he.mono fun _ h' => congrArg Prod.snd h'.1)
  obtain ⟨hya,_,hyf,hyp⟩ := s.transfer (W := V) hc hy hr
    (fun t => (canonicalCoupling_projections_adapted m I hI t).2) hb hv
    (he.mono fun _ h' => congrArg Prod.snd h'.2)
  exact hu R 𝒢 V _ _ hc hw hx hy hl hr hxa hya hxf hyf hxp hyp
    (he.mono fun _ h' => congrArg Prod.fst (h'.1.trans h'.2.symm))

/-- The factorization of stopped paths is simultaneous for the chosen map.
For each time the exceptional null set may depend on that time. -/
structure SolutionMap (L : ProbabilityMeasure (Paths D.T)) (U : Paths D.T → Paths D.T)
    (G : (ℝ × ℝ) × Paths D.T → Paths D.T) : Prop where
  borel : Measurable G
  recovers : id =ᵐ[(L : Measure (Paths D.T))] G ∘ input D U
  past : ∀ t : Icc (0:ℝ) D.T, ∃ f : (ℝ × ℝ) × PastVectorPaths t → Paths D.T, Measurable f ∧
    ∀ᵐ z ∂(L : Measure (Paths D.T)),
      vectorPathStop t (G (input D U z)) = f (vectorInputPastFutureEquiv t (input D U z)).1

theorem Source.decoder (s : Source h L c U) (hu : Unique.{0} h L c) :
    ∃ G, SolutionMap (D := D) L U G := by
  obtain ⟨G,hG,hreal,hfac⟩ := canonicalCoupling_decoder_of_diagonal D.pos.le
    (L : Measure (Paths D.T)) (input D U) s.measurable (natural D L)
    (fun t => le_relativeCompletedFiltration _ _ t) ((state_adapted (D.data P) L) (origin D)).measurable
    s.pair.adapted s.pair.independent (s.diagonal hu)
  exact ⟨G,hG,hreal,hfac⟩

end Limit

end Sequence

end
end LSV.Calibration.CIR
