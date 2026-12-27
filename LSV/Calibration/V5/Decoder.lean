/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Transfer
import LSV.Calibration.V5.Diagonal

/-!
# Diagonal coupling and recovery by a single measurable solution map
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}

variable {U : Paths d.T → Paths d.T}

theorem Source.diagonal (s : Source S U) (h : Selected S) (ha : Autonomous d)
    (hu : FactorUnique d μ) :
    let m : Measure (Paths d.T) := S.law
    let I := d.input U
    ∀ᵐ w ∂duplicateLaw (m.map I) (condDistrib id I m), w.2.1 = w.2.2 := by
  intro m I
  let R := duplicateLaw (m.map I) (condDistrib id I m)
  let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
  let V := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.1.2
  have hI : Measurable I := s.measurable
  let : IsProbabilityMeasure (m.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R duplicateLaw; infer_instance
  have hc : relativeCompletedFiltration R 𝒢 = 𝒢 := relativeCompletedFiltration_idempotent R _
  have h₀ : Measurable[natural d S.law (origin d)] (fun z => (I z).1) :=
    (S.sde.adapted _).measurable
  obtain ⟨hb,hv,hind,he⟩ :=
    canonicalCoupling_common_brownian d.T_pos.le m I hI h₀ s.pair.first s.pair.second s.pair.independent
  have hw : BrownianPair d R 𝒢 V := ⟨hb,hv,hind,fun t u htu =>
    canonicalCoupling_common_increment_hasLaw m I hI t u _ (s.pair.increments t u htu)⟩
  obtain ⟨hl,hr,_⟩ := canonical_duplicate_projections m I hI
  have hx : Measurable (fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.2.2) :=
    measurable_snd.comp measurable_snd
  obtain ⟨hxa,_,hxf,hxp⟩ := s.transfer (W := V) hc hx hl
    (fun t => (canonicalCoupling_projections_adapted m I hI t).1) hb hv
    (he.mono fun _ h' => congrArg Prod.snd h'.1)
  obtain ⟨hya,_,hyf,hyp⟩ := s.transfer (W := V) hc hy hr
    (fun t => (canonicalCoupling_projections_adapted m I hI t).2) hb hv
    (he.mono fun _ h' => congrArg Prod.snd h'.2)
  exact h.same_law_unique ha hu hc hw hx hy hl hr hxa hya hxf hyf hxp hyp
    (he.mono fun _ h' => congrArg Prod.fst (h'.1.trans h'.2.symm))

/-- The factorization of stopped paths is simultaneous for the chosen map.
For each time the exceptional null set may depend on that time. -/
structure SolutionMap (S : Solution A B μ Q) (U : Paths d.T → Paths d.T)
    (G : (ℝ × ℝ) × Paths d.T → Paths d.T) : Prop where
  borel : Measurable G
  recovers : id =ᵐ[(S.law : Measure (Paths d.T))] G ∘ d.input U
  past : ∀ t : Icc (0:ℝ) d.T, ∃ f : (ℝ × ℝ) × PastVectorPaths t → Paths d.T, Measurable f ∧
    ∀ᵐ z ∂(S.law : Measure (Paths d.T)),
      vectorPathStop t (G (d.input U z)) = f (vectorInputPastFutureEquiv t (d.input U z)).1

theorem Source.decoder (s : Source S U) (h : Selected S) (ha : Autonomous d)
    (hu : FactorUnique d μ) :
    ∃ G, SolutionMap S U G := by
  obtain ⟨G,hG,hreal,hfac⟩ := canonicalCoupling_decoder_of_diagonal d.T_pos.le
    (S.law : Measure (Paths d.T)) (d.input U) s.measurable (natural d S.law)
    (fun t => le_relativeCompletedFiltration _ _ t) (S.sde.adapted (origin d)).measurable
    s.pair.adapted s.pair.independent (s.diagonal h ha hu)
  exact ⟨G,hG,hreal,hfac⟩

theorem Source.inputs (s : Source S U)
    (ξ : Ω → ℝ × ℝ) (hξ : Measurable[ℱ (origin d)] ξ)
    (hμ : HasLaw ξ (μ : Measure (ℝ × ℝ)) ν) (hw : BrownianPair d ν ℱ W) :
    HasLaw (fun o => (ξ o,W o)) ((S.law : Measure (Paths d.T)).map (d.input U)) ν := by
  have h₀ : IdentDistrib (fun z : Paths d.T => z (origin d)) ξ (S.law : Measure _) ν :=
    ⟨(ContinuousMap.measurable_eval _).aemeasurable,hμ.aemeasurable,S.initial.trans hμ.map_eq.symm⟩
  have he := vector_brownian_input_identDistrib d.T_pos.le (S.law : Measure (Paths d.T)) ν
    (natural d S.law) ℱ _ ξ (S.sde.adapted (origin d)).measurable hξ h₀ U W
    s.pair.adapted hw.adapted s.pair.zero hw.zero s.pair.independent hw.independent
    (fun t u htu => ⟨(s.pair.increments t u htu).aemeasurable,(hw.increments t u htu).aemeasurable,
      (s.pair.increments t u htu).map_eq.trans (hw.increments t u htu).map_eq.symm⟩)
  exact ⟨he.aemeasurable_snd,he.map_eq.symm⟩

end
end LSV.Calibration.V5
