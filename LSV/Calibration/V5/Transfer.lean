/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Drivers
import LSV.StrongExistence.SpecifiedTwoDriverEquation
import LSV.StrongExistence.CanonicalCouplingDecoder
import LSV.StrongExistence.VectorBrownianInputLaw

/-!
# Transfer of the price-first pair to a law with the same joint distribution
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

omit [IsProbabilityMeasure ν] in
theorem BrownianPair.adapted (h : BrownianPair d ν ℱ W) (t : Icc (0:ℝ) d.T) :
    Measurable[ℱ t] (fun o => W o t) :=
  (h.first.stronglyAdapted t).measurable.prodMk (h.second.stronglyAdapted t).measurable

omit [IsProbabilityMeasure ν] in
theorem BrownianPair.borel (h : BrownianPair d ν ℱ W) : Measurable W :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (h.adapted t).mono (ℱ.le t) le_rfl

omit [IsProbabilityMeasure ν] in
theorem BrownianPair.zero (h : BrownianPair d ν ℱ W) :
    ∀ᵐ o ∂ν, W o (origin d) = 0 :=
  (h.first.zero_ae.and h.second.zero_ae).mono fun _ hw => Prod.ext hw.1 hw.2

structure Source (S : Solution A B μ Q) (U : Paths d.T → Paths d.T) : Prop where
  pair : BrownianPair d (S.law : Measure _) (natural d S.law) U
  price : LogPriceEquation S (S.law : Measure _) (natural d S.law) id U
  factor : FactorEquation d (S.law : Measure _) (natural d S.law) id U
  cash : CashEquation S (S.law : Measure _) (natural d S.law) id U

variable {U : Paths d.T → Paths d.T}

def Data.input (d : Data) (U : Paths d.T → Paths d.T) (z : Paths d.T) :=
  (z (origin d),U z)

theorem Source.measurable (s : Source S U) : Measurable (d.input U) :=
  (ContinuousMap.measurable_eval _).prodMk s.pair.borel

theorem Source.transfer (s : Source S U)
    (hc : relativeCompletedFiltration ν ℱ = ℱ) (hx : Measurable X)
    (hl : HasLaw X (S.law : Measure (Paths d.T)) ν)
    (ha : ∀ t, Measurable[ℱ t,natural d S.law t] X)
    (h₁ : FiniteHorizonBrownian d.T d.T_pos.le ν ℱ (fun t o => (W o t).1))
    (h₂ : FiniteHorizonBrownian d.T d.T_pos.le ν ℱ (fun t o => (W o t).2))
    (he : ∀ᵐ o ∂ν, U (X o) = W o) :
    StronglyAdapted ℱ (fun t o => X o t) ∧ LogPriceEquation S ν ℱ X W ∧
      FactorEquation d ν ℱ X W ∧ CashEquation S ν ℱ X W := by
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
  refine ⟨fun t => ((S.sde.adapted t).measurable.comp (ha t)).stronglyMeasurable,
    hrow _ _ s.price,hrow _ _ s.factor,?_⟩
  obtain ⟨J,hJ,hE⟩ := s.cash
  have hprog := adapted_path_coefficient_progressive (natural d S.law) id hXa _
    (d.cash_measurable S.equation.measurable)
  have hJ' := hJ.pullback (hT := d.T_pos) hu huc hprog X hx hl ha hc _ h₁ hwc he₁
  rw [← hl.map_eq] at hE
  exact ⟨J ∘ X,hJ',ae_of_ae_map hl.aemeasurable hE⟩

end
end LSV.Calibration.V5
