/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicGenerator

/-!
# From the weak joint equation to the divergence form (10.5)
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open Tensor (lift generator observable Regular)
open LSV.Interval (Point sliceAverage)
variable {u : ℝ → ℝ} {t : ℝ}


def weightedZ (z : ℝ × ℝ) := D.a z*U.F.q.q z*U.Z n z

def dWeightedZ (z : ℝ × ℝ) :=
  (U.F.q.q z*U.J z-D.a z*U.F.q.q z)*U.Z n z + D.a z*U.F.q.q z*U.turn n z

theorem weightedZ_derivative : ∀ᵐ t ∂Fisher.times D.T,
    SectionDerivative univ (row (U.weightedZ n) t) (row (U.dWeightedZ n) t) := by
  have hh := Score.derivative (D.target P) U.F.q U.F.equation
  have hm : Fisher.times D.T = volume.restrict (Icc 0 (D.data P).T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [← hm] at hh
  filter_upwards [hh,U.Z_derivative n] with t ht ht'
  exact ht.mul ht'

theorem raw_eq (u : ℝ → ℝ) (z : ℝ × ℝ) :
    U.F.q.q z*U.raw n u z =
      (u z.2*U.densitySource n z-deriv u z.2*U.densityFlow n z) +
      (U.dWeightedZ n z*deriv u z.2+U.weightedZ n z*deriv (deriv u) z.2)/2 := by
  unfold raw densitySource densityFlow flow dWeightedZ weightedZ
  ring

theorem integrate_raw (hu : Regular u)
    (hd : SectionDerivative univ (row (U.weightedZ n) t) (row (U.dWeightedZ n) t))
    (hf : Integrable (row (U.densityFlow n) t)) (hr : Integrable (row (U.densitySource n) t)) :
    (∫ x, U.F.q.q (t,x)*U.raw n u (t,x)) =
      (∫ x, u x*U.densitySource n (t,x)) - ∫ x, deriv u x*U.densityFlow n (t,x) := by
  obtain ⟨hg,hg',he⟩ := (LSV.Interval.sectionDerivative_univ_iff ..).mp hd
  have h₁ : Integrable (fun x => u x*U.densitySource n (t,x)) :=
    hr.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hu.1.continuous hu.2
  have h₂ : Integrable (fun x => deriv u x*U.densityFlow n (t,x)) :=
    hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hu.slope.1.continuous hu.slope.2
  have h₃ : Integrable (fun x => U.dWeightedZ n (t,x)*deriv u x) :=
    hg'.integrable_smul_right_of_hasCompactSupport hu.slope.1.continuous hu.slope.2
  have h₄ : Integrable (fun x => U.weightedZ n (t,x)*deriv (deriv u) x) :=
    hg.integrable_smul_right_of_hasCompactSupport hu.slope.slope.1.continuous hu.slope.slope.2
  have hh := he (deriv u) hu.slope.1 hu.slope.2
  unfold row at hh
  have h₅ : Integrable (fun x => u x*U.densitySource n (t,x)-deriv u x*U.densityFlow n (t,x)) :=
    h₁.sub h₂
  simp_rw [U.raw_eq n u]
  rw [integral_add h₅ ((h₃.fun_add h₄).div_const 2),integral_sub h₁ h₂,
    integral_div,integral_add h₃ h₄,hh,neg_add_cancel,zero_div,add_zero]

theorem balance_five (hu : Regular u) (H : Interior D c d) (hw : Integrable U.burden U.law) :
    ∀ᵐ t ∂spanTime c d, HasDerivAt (U.traceMass n u)
      ((∫ x, u x*U.densitySource n (t,x)) - ∫ x, deriv u x*U.densityFlow n (t,x)) t := by
  have h := U.terms n H hw
  filter_upwards [ae_mono H.times (U.trace_raw n hu),ae_mono H.times (U.weightedZ_derivative n),
    h.fi.prod_right_ae,h.ri.prod_right_ae] with t ht hd hf hr
  rwa [U.integrate_raw n hu hd hf hr] at ht

end Quadratic.Construction
end
end LSV.Calibration.CIR
