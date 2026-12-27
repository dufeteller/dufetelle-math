/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorBalance

/-!
# Integration by parts with three controlled approximation errors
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

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}

open LogApprox (clock)

variable (A : Gate.Room D.T j c d) {ε : ℝ} {Q : Field}

variable {w : ℝ} (s : Dynamic.Tuning p w (decay P)) {B H : ℝ}


theorem local_transfer (hw : Integrable U.burden U.law) (hl : 0 < l)
    (hk : endpointCost P D.T m+3 ≤ B)
    (h : U.Decomposition s B l j Q b e) (ht : U.Truncation n i l j) (ha : U.Accurate n i l j Q)
    (hi : Integrable (fun z => trim D.T j (time b) z*U.jump n i z) U.law)
    (hx : Integrable (fun z => trim D.T j (price e) z*U.flowDelta n i z) U.law) :
    Dynamic.Tuning.Transfer U.law B (Λ n) (U.part n i) l (U.jump n i) (U.flowDelta n i)
      (U.sourceDelta n i) (trim D.T j (time b)) (trim D.T j (price e)) (trim D.T j e) := by
  have hr : Integrable (fun z => trim D.T j e z*U.sourceDelta n i z) U.law :=
    (U.sourceDelta_integrable n i hw).bdd_mul
      (trim_meas D.T j h.smooth.continuous.measurable).aestronglyMeasurable h.split.remainder
  have hb : Integrable (U.bill n i j b e) U.law := (hi.add hx).sub hr
  obtain ⟨hg,hu⟩ := ht.flux e h.smooth h.small
  have hh : Integrable (U.discrepancy n i j Q b e) U.law :=
    (((ht.paid.add ha.1).sub hb).sub hg)
  have he := U.discrepancy_bound n i s hw hl h hh
  unfold discrepancy at he
  have hi' : Integrable (fun z => U.localPart n i j z + U.correction n i j Q z -
      U.bill n i j b e z) U.law := (ht.paid.add ha.1).sub hb
  rw [integral_sub hi' hg,
    integral_sub (ht.paid.fun_add ha.1) hb,integral_add ht.paid ha.1] at he
  unfold Dynamic.Tuning.Transfer
  have hL := Λ_one n
  have hc : endpointCost P D.T m*Λ n*l+3*l ≤ B*Λ n*l := by
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (zero_le_one.trans hL)) hl.le
    linarith only [hu,mul_le_mul_of_nonneg_right hL hl.le]
  have hv : |U.part n i - (∫ z, U.bill n i j b e z ∂U.law)| ≤ B*Λ n*l := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    obtain ⟨h₃,h₄⟩ := abs_le.mp ht.error
    obtain ⟨h₅,h₆⟩ := abs_le.mp ha.2
    obtain ⟨h₇,h₈⟩ := abs_le.mp hu
    constructor <;> linarith only [hc,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  unfold bill at hv
  rwa [integral_sub (hi.fun_add hx) hr,integral_add hi hx] at hv
end Quadratic.Construction
end
end LSV.Calibration.CIR
