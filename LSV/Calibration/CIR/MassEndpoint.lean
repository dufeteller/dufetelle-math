/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassTrimming
import LSV.Calibration.CIR.MassSplit

/-!
# Endpoint bound for localised dyadic increments using only the weak price equation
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
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)


open Chain (area line spanTime row tested)
open scoped ContDiff
open LogApprox (slab time price current ht hx clock)
open InteriorFlow
variable {c d l δ ε J : ℝ} {a e f g Q ψ : Field}
variable {N : ℕ} (A : Gate.Room D.T j c d)

def edgeCost (P : Parameters) (T : ℝ) (m : ℕ) := 2*T^m*(2*(2*movingCap P))

def trimmedBill (j : ℕ) (a e : Field) (z : ℝ × ℝ) :=
  trim D.T j (time a) z*U.increment R n i z + trim D.T j (price e) z*U.massFlux R n i z -
    trim D.T j e z*U.massSource R n i z

def trimmedNet (j : ℕ) (Q a e : Field) (z : ℝ × ℝ) :=
  U.trimmedPair R n i j z + U.trimmedError R n i j Q z - U.trimmedBill R n i j a e z - U.trimmedFlux R n i j e z

theorem trimmed_eq (h : U.MassSplit R δ J l j Q a e) (z : ℝ × ℝ) :
    U.trimmedNet R n i j Q a e z =
      Gate.inside D.T j (U.massTest R n i e) (fun z => e z*U.massFlux R n i z) z := by
  unfold trimmedNet trimmedPair trim trimmedError trimmedBill trimmedFlux Gate.inside massTest Chain.tested
  by_cases hz : Gate.keep D.T j z = 0
  · simp [trim,hz]
  simp only [trim,h.identity z hz]
  ring

theorem trimmed_bound (hw : Integrable U.burden U.law) (hl : 0 < l)
    (h : U.MassSplit R δ J l j Q a e) (hi : Integrable (U.trimmedNet R n i j Q a e) U.law) :
    |∫ z, U.trimmedNet R n i j Q a e z ∂U.law| ≤ edgeCost P D.T m*l := by
  have he : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ e z := fun _ _ => h.smooth.contDiffAt
  have hu := movingCap_pos P
  have hb : ∀ᵐ z ∂U.law, |e z*U.increment R n i z| ≤ 2*l*(2*movingCap P) := by
    filter_upwards [U.paid_values] with z hz
    rw [abs_mul]
    exact mul_le_mul (h.small z) (U.increment_bound R n i hz) (abs_nonneg _) (by positivity)
  obtain ⟨hj,hk'⟩ := U.ends_bound j (f := fun z => e z * U.increment R n i z) (by positivity)
    ((U.smooth_meas he).mul (U.increment_meas R n i).aestronglyMeasurable) hb
  have hp := Gate.edge_pos D.pos j
  have H : Interior D (Gate.edge D.T j) (D.T-Gate.edge D.T j) :=
    ⟨hp,Gate.edge_lt D.pos j,sub_le_self _ hp.le⟩
  have hx := U.mass_global R n i hw H (Gate.test_smooth D.pos U.F.m j he)
    (Gate.test_compact D.pos U.F.m j e) (fun _ ht => Gate.test_zero D.pos ht)
  have hh : (∫ z, z.1^U.F.m*U.trimmedNet R n i j Q a e z +
      Gate.ends D.T U.F.m j z*(e z*U.increment R n i z) ∂U.F.prices) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hx
    filter_upwards [U.price_ac.ae_le U.interior_dates] with z hz
    rw [U.trimmed_eq R n i h z]
    exact (Gate.expand D.pos he (U.increment R n i) (U.massFlux R n i) (U.massSource R n i)
      U.F.m j hz).symm
  rw [integral_add ((U.F.paid_transfer _).1.mp hi) hj] at hh
  rw [law,(U.F.paid_transfer _).2,eq_neg_of_add_eq_zero_left hh,abs_neg]
  exact hk'.trans_eq (by rw [U.power,edgeCost]; ring)
end Quadratic.Construction
end
end LSV.Calibration.CIR
