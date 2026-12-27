/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GateExtension

/-!
# Relative price control and a local estimate for the logarithmic time derivative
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


include A in
theorem room_interior : Interior D c d :=
  ⟨A.pos,by linarith [A.pos,A.gap,A.upper,Gate.edge_lt D.pos j],by linarith [A.pos,A.upper]⟩

def Close (j : ℕ) (Q : Field) (ε : ℝ) :=
  ∀ z, Gate.keep D.T j z ≠ 0 → 0 < Q z ∧ U.F.q.q z ≤ 2*Q z ∧ |U.F.q.q z-Q z| ≤ ε*Q z

include A in
theorem relative_price (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, U.Close j (U.smoothQ c d k) ε := by
  have H := room_interior A
  obtain ⟨a,ha,hh⟩ := (D.target P).strip U.F.equation U.F.q (R := (radius j)⁻¹) A.pos
  filter_upwards [U.price_uniform H (radius j)⁻¹ (lt_min (half_pos ha)
    (mul_pos hε (half_pos ha)))] with k hk
  intro z hz
  have hs := A.inside hz
  have hx := (A.active hz).2
  have hb : a ≤ U.F.q.q z := hh _ ⟨by linarith [hs.1,A.pos],by change z.1 ≤ D.T; linarith [hs.2,H.le,A.pos]⟩ _
    (abs_le.mp hx)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hk z hs hx)
  rw [abs_sub_comm] at h₁ h₂
  have hc := (le_abs_self _).trans h₁
  exact ⟨by linarith,by linarith,h₂.trans (mul_le_mul_of_nonneg_left (by linarith) hε.le)⟩

def rate (Q : Field) (z : ℝ × ℝ) := time Q z/Q z

theorem rate_meas (Q : Field) (hm : Measurable Q) : Measurable (rate Q) :=
  (LogApprox.meas_part Q (1,0)).div hm

include A in
theorem rate_error (hk : 1/((k:ℝ)+1) ≤ c)
    (h : U.Close j (U.smoothQ c d k) ε) (hz : Gate.keep D.T j z ≠ 0) :
    let Q := U.smoothQ c d k
    |U.F.q.q z*(rate Q z-U.β z)| ≤
      2*|lsvMollify k (U.tClip c d) z-U.tClip c d z|+ε*(U.F.q.q z*|U.β z|) := by
  have H := room_interior A
  have hs := A.inside hz
  have hu : z.1 ∈ Icc c d := ⟨by linarith [hs.1,A.pos],by linarith [hs.2,A.pos]⟩
  obtain ⟨he,hq⟩ := U.clip_eq (z := z) H hu U.β
  obtain ⟨hp,hb,hc⟩ := h z hz
  have ht' := (U.clipped_time H).derivative (U.qClip_int H) (U.tClip_int H) hk (z := z) hs
  let Q := U.smoothQ c d k z
  let q := U.F.q.q z
  let F := lsvMollify k (U.tClip c d) z
  have hh : q*(F/Q-U.β z) = q/Q*(F-q*U.β z)+(q-Q)/Q*(q*U.β z) := by
    have hh' : 0 < Q := hp
    field_simp
    ring
  change |q*(time (U.smoothQ c d k) z/Q-U.β z)| ≤ 2*|F-U.tClip c d z|+ε*(q*|U.β z|)
  rw [show time (U.smoothQ c d k) z = F from ht',hh,show U.tClip c d z = q*U.β z from he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,abs_div,abs_div,abs_of_pos (show 0 < q from hq),
    abs_of_pos (show 0 < Q from hp)]
  exact add_le_add (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hb) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hc) (mul_nonneg hq.le (abs_nonneg _)))
end Quadratic.Construction
end
end LSV.Calibration.CIR
