/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTransfer

/-!
# Local logarithmic decomposition on the initial weighted law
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


structure Decomposition (s : Dynamic.Tuning p w (decay P)) (B l : ℝ) (j : ℕ)
    (Q b e : Field) : Prop where
  smooth : ContDiff ℝ ∞ e
  small : ∀ z, |e z| ≤ 2*l
  identity : ∀ z, Gate.keep D.T j z ≠ 0 → time e z = rate Q z - time b z
  split : s.Split U.law B l (trim D.T j (time b)) (trim D.T j (price e)) (trim D.T j e)

include A in
theorem decompose (hc : U.Close j Q ε) (hq : LogApprox.Flow (Ioo (c+c) (d-c)) N Q f g)
    (hH : 2 ≤ H) (hB : 2*H ≤ B) (hl : 0 < l)
    (h : LogApprox.Resolved (LogApprox.law (instants D.T m c d) Q) (slab (Ioo (c+c) (d-c)))
      s.P s.η H l (LogApprox.Flow.target Q) b) :
    ∃ e, U.Decomposition s B l j Q b e := by
  let u := LogApprox.Flow.target Q - b
  let e := Gate.extend D.T c u
  have hu : ∀ z ∈ slab (Ioo (c+c) (d-c)), ContDiffAt ℝ ∞ u z := fun z hz =>
    ((hq.point hz).log (hq.pos z hz).ne').sub (h.1 z hz).1
  have he : ContDiff ℝ ∞ e := A.smooth hu
  have hb : ∀ z, |e z| ≤ 2*l := A.bound hl.le (fun z hz => (h.1 z hz).2)
  have heq (z : ℝ × ℝ) (hz : Gate.keep D.T j z ≠ 0) : fderiv ℝ e z = fderiv ℝ u z :=
    (A.agree hz u).fderiv_eq
  refine ⟨e,he,hb,?_,?_⟩
  · intro z hz
    have hs : z ∈ slab (Ioo (c+c) (d-c)) := A.inside hz
    rw [time,heq z hz]
    exact (ht (hu z hs)).unique (((ht (hq.point hs)).log (hq.pos z hs).ne').sub
      (ht (h.1 z hs).1))
  have hp := show 0 < s.P by linarith [s.large]
  have h₁ := U.trim_budget A hc hq.toModel (LogApprox.meas_part b (1,0)) hp (by positivity) h.2.1
  have h₂ := U.trim_budget A hc hq.toModel (LogApprox.meas_part u (0,1)) hp one_pos h.2.2
  have hh : trim D.T j (price e) = trim D.T j (price u) := by
    funext z
    by_cases hz : Gate.keep D.T j z = 0
    · simp [trim,hz]
    rw [trim,trim,price,price,heq z hz]
  erw [← hh] at h₂
  refine ⟨⟨h₁.integrable,h₁.upper.trans hB⟩,⟨h₂.integrable,h₂.upper.trans hB⟩,
    ae_of_all _ fun z => ?_⟩
  rw [trim,abs_mul]
  exact ((mul_le_of_le_one_left (abs_nonneg _) (Gate.keep_bound ..)).trans
    (hb z)).trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
end Quadratic.Construction
end
end LSV.Calibration.CIR
