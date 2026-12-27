/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PathSDE
import LSV.Calibration.V5.PathPrice
import LSV.Calibration.V5.Sobolev

/-!
# One physical law for (13), calibration, and both assertions of (14)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}


/-- The selected law is independent of the scale integrability test (9). -/
structure Solution (H : Target d) (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Q : ℝ → ProbabilityMeasure ℝ) where
  p : Cylinder → ℝ
  ν : ℝ → ProbabilityMeasure (ℝ × ℝ)
  law : ProbabilityMeasure (Paths d.T)
  scalar : PriceEquation d.a d.T Q
  equation : Equation H B μ Q p ν
  path : equation.PathLaw law
  nonexit : ∀ᵐ z ∂(law : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I
  sde : WeakSDE d p law
  price : Martingale (fun t (z : Paths d.T) => exp (z t).1) (natural d law) (law : Measure _)
  regular : ∀ {δ r : ℝ}, 0 < δ → B.Allows r →
    LSV.Interval.Sobolev d.scalarModel (d.scalarModel.extended p) δ r

namespace Solution
variable (S : Solution H B μ Q)

theorem initial : (S.law : Measure (Paths d.T)).map (fun z => z (origin d)) =
    (μ : Measure (ℝ × ℝ)) := by
  rw [S.path.marginal]
  exact congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ))) S.equation.start

theorem projected (t : Icc (0:ℝ) d.T) :
    (S.law : Measure (Paths d.T)).map (fun z => (z t).1) = (Q t.val : Measure ℝ) :=
  S.path.projected t

theorem density :
    (d.scalarModel.clock.prod (S.law : Measure (Paths d.T))).map (Equation.PathLaw.sample d) =
      d.scalarModel.ambient.withDensity (fun w => ENNReal.ofReal (d.scalarModel.extended S.p w)) :=
  S.path.occupation.trans (d.scalarModel.occupation_extended S.equation.measurable)

theorem characteristics :
    Integrable (d.variance S.p) (d.scalarModel.occupation S.p) ∧
    Integrable d.b (d.scalarModel.occupation S.p) ∧
    Integrable (fun w => d.eta w^2) (d.scalarModel.occupation S.p) ∧
    Integrable (d.covariance S.p) (d.scalarModel.occupation S.p) :=
  S.equation.coefficients

def observe (d : Data) (t : ℝ) (z : Paths d.T) := z (scalarTimeClamp d.T d.T_pos.le t)

theorem observe_law (t : ℝ) (ht : t ∈ Icc 0 d.T) :
    (S.law : Measure (Paths d.T)).map (observe d t) = (S.ν t : Measure (ℝ × ℝ)) := by
  unfold observe
  rw [S.path.marginal,scalarTimeClamp_value _ _ _ ht]

/-- (i), including positivity everywhere, for the original unnormalized variance. -/
def Calibrated : Prop :=
  Measurable (d.physical S.p) ∧ (∀ z, 0 < d.physical S.p z) ∧
  (∀ t x y, d.a (t,x)*d.V (t,x,y)/d.physical S.p (t,x) = d.variance S.p (t,x,y)) ∧
    ∀ᵐ t ∂d.scalarModel.clock,
      let m := (S.law : Measure (Paths d.T))
      let V := fun z => d.V (t,observe d t z)
      let M := fun z => d.physical S.p (t,(observe d t z).1)
      Integrable V m ∧ Integrable M m ∧
        M =ᵐ[m] m[V | MeasurableSpace.comap (fun z => (observe d t z).1) inferInstance]

theorem calibrated (hc : B.ScaleIntegrable Q) : S.Calibrated :=
  ⟨S.equation.physical_borel.1,S.equation.physical_borel.2,d.physical_eq S.p,
    S.equation.physical_conditional hc _ (observe d) (fun _ => ContinuousMap.measurable_eval _)
      ((ae_restrict_mem measurableSet_Icc).mono S.observe_law)⟩

end Solution

theorem Sequence.Limit.solution {Ω : Type*} [MeasurableSpace Ω]
    {Z : Coupling d μ Ω} {Y : ScoreData B Z.Q} {φ : ℕ → smoothCompactTests}
    {F : Sequence H Y φ} (R : F.Limit) (hφ : Tests.Core φ) (hμ : P.Initial μ)
    (eq : PriceEquation d.a d.T Z.Q)
    (price : ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Z.Q 0 : Measure ℝ)) :
    ∃ S : Solution H B μ Z.Q, S.p = R.p ∧ S.ν = R.ν := by
  have E := R.equation hφ
  have : IsFiniteMeasure (d.scalarModel.occupation R.p) := R.density.finite_occupation
  obtain ⟨L,hL⟩ := E.superposition
  obtain ⟨sde⟩ := hL.sde hμ
  exact ⟨⟨R.p,R.ν,L,eq,E,hL,hL.nonexit hμ,sde,hL.true_price hμ price,
    fun hδ hr => F.plane_sobolev hr.1 hδ hr R.strict R.density E⟩,rfl,rfl⟩

theorem weak_of_score {Ω : Type*} [MeasurableSpace Ω]
    {Z : Coupling d μ Ω} (H : Target d) (Y : ScoreData B Z.Q)
    (hμ : P.Initial μ) (eq : PriceEquation d.a d.T Z.Q)
    (price : ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Z.Q 0 : Measure ℝ))
    (hc : B.ScaleIntegrable Z.Q) : ∃ S : Solution H B μ Z.Q, S.Calibrated := by
  obtain ⟨φ,hφ⟩ := Tests.exists_core
  obtain ⟨F⟩ := sequence_exists H Y hμ eq φ
  obtain ⟨R⟩ := F.limit_exists hφ
  obtain ⟨S,_⟩ := R.solution hφ hμ eq price
  exact ⟨S,S.calibrated hc⟩

/-- All conclusions of Theorem 1 with the extra scalar second derivative.
The factor and correlation have just the V5 bounds. -/
theorem weak_smooth (H : Target d) (J : SecondDerivative d)
    (B : Bounds P D) (hμ : P.Initial μ)
    (hc : ∀ Z : Coupling d μ (PriceSpace d), PriceEquation d.a d.T Z.Q →
      B.ScaleIntegrable Z.Q) :
    ∃ (Q : ℝ → ProbabilityMeasure ℝ) (S : Solution H B μ Q), S.Calibrated := by
  obtain ⟨Z,eq,⟨Y⟩,price⟩ := H.scored_coupling J B hμ
  exact ⟨_,weak_of_score H Y hμ eq price (hc Z eq)⟩

end
end LSV.Calibration.V5
