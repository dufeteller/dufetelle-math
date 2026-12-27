/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorLayers

/-!
# Uniform local resolutions from weighted moments and the weak price equation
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


theorem uniform_resolutions (D : Market) (hm : threshold s ≤ m) :
    ∃ B > (0:ℝ), ∀ B' ≥ B, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)} (U : Construction (D.withTarget A) P μ m),
        U.LocalResolutions s B' := by
  let N := 2*m
  have he : (N:ℝ) = 2*m := by unfold N; push_cast; rfl
  have ht : 4*s.P ≤ N := by linarith [(max_le_iff.mp hm).2]
  have hn : N ≠ 0 := by intro h; rw [h,Nat.cast_zero] at ht; linarith [s.large]
  obtain ⟨J,hJ,hj⟩ := uniform_toll D P (by linarith [s.large] : 1 ≤ (N:ℝ))
    (by linarith : (N:ℝ)/2 ≤ (m:ℝ))
  obtain ⟨L,hL,hb⟩ := LogApprox.lemma_seven s.large s.small.1.le ht
    (by positivity : 0 ≤ 2^m*J)
  refine ⟨2*L,by linarith,?_⟩
  intro B hB a A ha μ V n i j l hl
  have hv := hj A ha V
  have H := Gate.room (D.withTarget A).pos j
  have hr := room_interior (D := D.withTarget A) H
  obtain ⟨k,hk,hc,hu⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds H.pos)).and ((V.relative_price H one_pos).and (V.accurate n i H hl.1))).exists
  have hf := V.smooth_equation hr hk.le hn hv
  have hg := V.smooth_budget hr hv hk.le
  have hh := hb hf (instants_dates _ _ _ _) hg l hl
  obtain ⟨e,he⟩ := V.decompose H s hc hf hL hB hl.1 hh
  exact ⟨_,_,e,he,hu⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
