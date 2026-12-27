/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassEndpoint
import LSV.Calibration.CIR.MassResolutions

/-!
# Transfer of the time derivative with a scale-independent endpoint cost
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

theorem mass_transfer (hw : Integrable U.burden U.law) (hl : 0 < l)
    (h : U.MassSplit R δ J l j Q a e) (ht : U.Trimming R n i l j) (ha : U.MassAccurate R n i l j Q)
    (hi : Integrable (fun z => trim D.T j (time a) z*U.increment R n i z) U.law)
    (hx : Integrable (fun z => trim D.T j (price e) z*U.massFlux R n i z) U.law)
    (hr : Integrable (fun z => trim D.T j e z*U.massSource R n i z) U.law) :
    Dynamic.Tuning.Transfer U.law (edgeCost P D.T m+3) 1 (U.localPair R n i) l (U.increment R n i) (U.massFlux R n i)
      (U.massSource R n i) (trim D.T j (time a)) (trim D.T j (price e)) (trim D.T j e) := by
  have hb : Integrable (U.trimmedBill R n i j a e) U.law := (hi.add hx).sub hr
  obtain ⟨hg,hu⟩ := ht.flux e h.smooth h.small
  have hh : Integrable (U.trimmedNet R n i j Q a e) U.law :=
    (((ht.paid.add ha.1).sub hb).sub hg)
  have he := U.trimmed_bound R n i hw hl h hh
  unfold trimmedNet at he
  have hi' : Integrable (fun z => U.trimmedPair R n i j z + U.trimmedError R n i j Q z -
      U.trimmedBill R n i j a e z) U.law := (ht.paid.add ha.1).sub hb
  rw [integral_sub hi' hg,
    integral_sub (ht.paid.fun_add ha.1) hb,integral_add ht.paid ha.1] at he
  unfold Dynamic.Tuning.Transfer
  have hc : edgeCost P D.T m*l+3*l = (edgeCost P D.T m+3)*1*l := by ring
  have hv : |U.localPair R n i - (∫ z, U.trimmedBill R n i j a e z ∂U.law)| ≤ (edgeCost P D.T m+3)*1*l := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    obtain ⟨h₃,h₄⟩ := abs_le.mp ht.error
    obtain ⟨h₅,h₆⟩ := abs_le.mp ha.2
    obtain ⟨h₇,h₈⟩ := abs_le.mp hu
    constructor <;> linarith only [hc,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  unfold trimmedBill at hv
  rwa [integral_sub (hi.fun_add hx) hr,integral_add hi hx] at hv
end Quadratic.Construction
end
end LSV.Calibration.CIR
