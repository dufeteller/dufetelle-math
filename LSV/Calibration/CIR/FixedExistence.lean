/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PrescribedMean
import LSV.Calibration.CIR.Corollary
import LSV.Calibration.CIR.StrongHolder

/-!
# Fixed-mean uniqueness for solutions constructed through the rank limit
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model point measurable_point)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}


namespace Extension
open LSV.Interval.Clock
variable {K : ℝ≥0} {φ : ℕ → smoothCompactTests}


def reference (F : Sequence D P μ φ) : Reference D P μ :=
  ⟨F.Z,F.equation,F.q⟩

def curve {F : Sequence D P μ φ} (L : F.Limit) : (reference F).Curve where
  ν := L.ν
  p := L.p
  continuous := L.continuous
  start := L.start
  lives := L.lives
  price := L.price
  measurable := L.measurable
  nonnegative := L.nonnegative
  density := L.density.1
  weighted_density := L.weighted_density.1
  marginal_eq := L.marginal_eq
  slices := L.slices

theorem balanced {F : Sequence D P μ φ} (L : F.Limit) (hφ : V5.Tests.Core φ) :
    (curve L).Balanced :=
  fun f _ ht => (L.balance hφ f ht).trans ((curve L).rhs_eq f ht).symm

/-- All conclusions of the strong existence results of the CIR extension
refer to the same physical curve, conditional mean and path law. -/
def StrongCalibration.{u} (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  ∃ (F : Reference D P μ) (h : F.Curve) (Q : ProbabilityMeasure (Paths D.T)),
    h.Balanced ∧ h.WeakSolution Q ∧ StripEnergy D P F.q.q h.p .plain ∧
    ∀ c : Convention D, Reference.Curve.FixedUniqueness.{u} h Q c

theorem strong_of_curve.{u} {F : Reference D P μ} (h : F.Curve) (hb : h.Balanced)
    (hr : D.Spatial K) (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (he : StripEnergy D P F.q.q h.p .plain) : StrongCalibration.{u} D P μ := by
  obtain ⟨Q,hQ⟩ := h.weak_solution hb hx
  exact ⟨F,h,Q,hb,hQ,he,Reference.Curve.proposition_four hQ hr he⟩

theorem theorem_two_i.{u} (D : Market) (P : Parameters) (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {β : ℝ × ℝ → ℝ} (hβ : Score.TimeScore D.T ((D.target P).prices μ) β) :
    StrongCalibration.{u} D P μ := by
  obtain ⟨φ,hφ,F,_,_,h,_,_,_,he⟩ := weak_time_score D P hr hx hy hi hβ (le_refl 2)
  exact strong_of_curve (curve h) (balanced h hφ) hr hx he

theorem corollary_one.{u} (D : Market) (P : Parameters) (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (ha : Fisher.Temporal D.T D.a ∨ Fisher.SpatialSecond D.T D.a) :
    StrongCalibration.{u} D P μ := by
  obtain ⟨_,q,hq⟩ := (D.target P).scalar_proposition μ
  obtain ⟨_,hβ⟩ := Fisher.lemma_three (D.target P) q hq.equation ha
  exact theorem_two_i D P hr hx hy hi hβ

end Extension
end
end LSV.Calibration.CIR
