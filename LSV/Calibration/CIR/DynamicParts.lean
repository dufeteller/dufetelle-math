/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicLogarithm
import LSV.Calibration.CIR.TimeDerivative

/-!
# The score integration by parts formula on the weighted law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


variable {f g : Field}

theorem paid_rows (h : Integrable f U.law) :
    ∀ᵐ t ∂Fisher.times D.T, Integrable (fun x => f (t,x)) (U.F.Z.Q t : Measure ℝ) := by
  have hi := (U.F.paid_transfer _).1.mp h
  filter_upwards [(Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.1,
    ae_restrict_mem measurableSet_Ioc] with t ht hs
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_pos hs.1 U.F.m).ne') _).mp ht

theorem paid_integral (h : Integrable f U.law) :
    (∫ z, f z ∂U.law) =
      ∫ t in Ioc 0 D.T, t^U.F.m*(∫ x, f (t,x) ∂(U.F.Z.Q t : Measure ℝ)) := by
  rw [law,(U.F.paid_transfer _).2,(U.F.price_integral ((U.F.paid_transfer _).1.mp h)).2]
  simp only [integral_const_mul]

theorem parts
    (hd : ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ (fun x => f (t,x)) (fun x => g (t,x)))
    (hi : Integrable (fun z => U.J z*f z) U.law)
    (hj : Integrable (fun z => U.β z*f z) U.law)
    (hk : Integrable (fun z => U.J z*g z) U.law) :
    (∫ z, U.J z*g z ∂U.law) = -2*(∫ z, U.β z*f z ∂U.law) := by
  have hh : Integrable (fun z => 2*U.β z*f z) U.law := by
    simpa only [mul_assoc] using hj.const_mul 2
  have he : (∫ z, 2*U.β z*f z ∂U.law) = 2*∫ z, U.β z*f z ∂U.law := by
    simp only [mul_assoc,integral_const_mul]
  rw [neg_mul,← he,U.paid_integral hk,U.paid_integral hh,← integral_neg]
  apply integral_congr_ae
  have hq := Score.TimeScore.flux_derivative (D.target P) U.F.q U.F.equation U.score
  filter_upwards [hd,U.paid_rows hi,U.paid_rows hh,U.paid_rows hk,hq,
    ae_restrict_mem measurableSet_Ioc] with t ht ht₁ ht₂ ht₃ ht₄ hs
  rw [Score.line_parts U.F.q hs (g := fun x => U.J (t,x)) (G := fun x => 2*U.β (t,x))
    ht₄ ht ht₁ ht₂ ht₃,mul_neg]

end Quadratic.Construction
end
end LSV.Calibration.CIR
