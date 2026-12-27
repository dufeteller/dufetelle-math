/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassGlobal

/-!
# Splitting the local logarithm for an arbitrary moment order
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

structure MassSplit (δ J l : ℝ) (j : ℕ)
    (Q a e : Field) : Prop where
  smooth : ContDiff ℝ ∞ e
  small : ∀ z, |e z| ≤ 2*l
  identity : ∀ z, Gate.keep D.T j z ≠ 0 → time e z = rate Q z - time a z
  timeCost : Budget U.law (fun z => (|trim D.T j (time a) z|/l^(-1-δ))^(R.k:ℝ)) J
  priceCost : Budget U.law (fun z => (|trim D.T j (price e) z|/1)^(R.k:ℝ)) J

include A in
theorem mass_decompose (hc : U.Close j Q ε) (hq : LogApprox.Flow (Ioo (c+c) (d-c)) N Q f g)
    (hB : 2*H ≤ J) (hl : 0 < l)
    (h : LogApprox.Resolved (LogApprox.law (instants D.T m c d) Q) (slab (Ioo (c+c) (d-c)))
      R.k δ H l (LogApprox.Flow.target Q) a) :
    ∃ e, U.MassSplit R δ J l j Q a e := by
  let u := LogApprox.Flow.target Q - a
  let e := Gate.extend D.T c u
  have hu : ∀ z ∈ slab (Ioo (c+c) (d-c)), ContDiffAt ℝ ∞ u z := fun z hz =>
    ((hq.point hz).log (hq.pos z hz).ne').sub (h.1 z hz).1
  have he : ContDiff ℝ ∞ e := A.smooth hu
  have hb : ∀ z, |e z| ≤ 2*l := A.bound hl.le (fun z hz => (h.1 z hz).2)
  have heq (z : ℝ × ℝ) (hz : Gate.keep D.T j z ≠ 0) : fderiv ℝ e z = fderiv ℝ u z :=
    (A.agree hz u).fderiv_eq
  suffices hi : (∀ z, Gate.keep D.T j z ≠ 0 → time e z = rate Q z - time a z) ∧
      Budget U.law (fun z => (|trim D.T j (time a) z|/l^(-1-δ))^(R.k:ℝ)) J ∧
      Budget U.law (fun z => (|trim D.T j (price e) z|/1)^(R.k:ℝ)) J from
    ⟨e,he,hb,hi.1,hi.2.1,hi.2.2⟩
  constructor
  · intro z hz
    have hs : z ∈ slab (Ioo (c+c) (d-c)) := A.inside hz
    rw [time,heq z hz]
    exact (ht (hu z hs)).unique (((ht (hq.point hs)).log (hq.pos z hs).ne').sub
      (ht (h.1 z hs).1))
  have hp := show 0 < (R.k:ℝ) by linarith [R.large]
  have h₁ := U.trim_budget A hc hq.toModel (LogApprox.meas_part a (1,0)) hp (by positivity) h.2.1
  have h₂ := U.trim_budget A hc hq.toModel (LogApprox.meas_part u (0,1)) hp one_pos h.2.2
  have hh : trim D.T j (price e) = trim D.T j (price u) := by
    funext z
    by_cases hz : Gate.keep D.T j z = 0
    · simp [trim,hz]
    rw [trim,trim,price,price,heq z hz]
  erw [← hh] at h₂
  exact ⟨⟨h₁.integrable,h₁.upper.trans hB⟩,⟨h₂.integrable,h₂.upper.trans hB⟩⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
