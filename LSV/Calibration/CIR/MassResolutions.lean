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
# Uniform log-price resolutions for the exponent k selected in (56)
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


def MassResolutions (δ J : ℝ) :=
  ∀ n i j, ∀ l ∈ Ioc (0:ℝ) 1, ∃ Q a e : Field,
    U.MassSplit R δ J l j Q a e ∧ U.MassAccurate R n i l j Q

theorem mass_resolutions (D : Market) (hδ : 0 ≤ δ) (hm : 2*(R.k:ℝ) ≤ m) :
    ∃ B > (0:ℝ), ∀ B' ≥ B, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)} (U : Construction (D.withTarget A) P μ m),
        U.MassResolutions R δ B' := by
  let N := 2*m
  have he : (N:ℝ) = 2*m := by unfold N; push_cast; rfl
  have ht : 4*(R.k:ℝ) ≤ N := by linarith [hm]
  have hn : N ≠ 0 := by intro h; rw [h,Nat.cast_zero] at ht; linarith [R.large]
  obtain ⟨J,hJ,hj⟩ := uniform_toll D P (by linarith [R.large] : 1 ≤ (N:ℝ))
    (by linarith : (N:ℝ)/2 ≤ (m:ℝ))
  obtain ⟨L,hL,hb⟩ := LogApprox.lemma_seven R.large hδ ht
    (by positivity : 0 ≤ 2^m*J)
  refine ⟨2*L,by linarith,?_⟩
  intro B hB a A ha μ V n i j l hl
  have hv := hj A ha V
  have H := Gate.room (D.withTarget A).pos j
  have hr := room_interior (D := D.withTarget A) H
  obtain ⟨k,hk,hc,hu⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds H.pos)).and ((V.relative_price H one_pos).and (V.mass_accurate R n i H hl.1))).exists
  have hf := V.smooth_equation hr hk.le hn hv
  have hg := V.smooth_budget hr hv hk.le
  have hh := hb hf (instants_dates _ _ _ _) hg l hl
  obtain ⟨e,he⟩ := V.mass_decompose R H hc hf hB hl.1 hh
  exact ⟨_,_,e,he,hu⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
