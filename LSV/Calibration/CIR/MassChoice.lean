/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassFees

/-!
# Choosing the approximation length and summing the five powers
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


open Truncated (Mild depth sourcePower)
variable {u T l γ δ J c : ℝ}


def massLength (γ c : ℝ) (z : ℕ × ℕ) := c*radius (depth z)^γ

theorem length_range (hγ : 0 < γ) (hc : c ∈ Ioc (0:ℝ) 1) (z : ℕ × ℕ) :
    massLength γ c z ∈ Ioc (0:ℝ) 1 := by
  have hp := rpow_pos_of_pos (radius_pos (depth z)) γ
  exact ⟨mul_pos hc.1 hp,(mul_le_of_le_one_left hp.le hc.2).trans
    (rpow_le_one (radius_pos _).le (radius_le _) hγ.le)⟩

def endsWeight (P : Parameters) (T : ℝ) (m : ℕ) (γ : ℝ) (z : ℕ × ℕ) :=
  (edgeCost P T m+3)*radius (depth z)^γ

def fiveTerms (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J γ δ c N : ℝ) :=
  (∑' z, rootWeight R u T m B H J γ δ c z)*√N +
    (∑' z, dualWeight R u T m B H J z)*N^Gain.dual R.k +
    (∑' z, sourceWeight R u T m B H γ z)*(c*N) +
    (∑' z, endsWeight P T m γ z)*c

theorem charge_sum (N : ℝ) (hγ : (1+R.α)/2 < γ) (hδ : γ*(1+δ) < Gain.eta P.ν R.k)
    (hc : 0 < c) :
    HasSum (fun z : ℕ × ℕ => massCharge R u T m B H J δ
      (massLength γ c z) N z.1 z.2) (fiveTerms R u T m B H J γ δ c N) := by
  obtain ⟨hf,hg,hh⟩ := weight_sums (u := u) (T := T) (m := m) (B := B) (H := H)
    (J := J) (c := c) R hγ hδ
  have hi : Summable (endsWeight P T m γ) :=
    (Mild.const _) _ (show 0 < γ by linarith [R.α_pos])
  have hs := (((hf.hasSum.mul_right (√N)).add (hg.hasSum.mul_right (N^Gain.dual R.k))).add
    (hh.hasSum.mul_right (c*N))).add (hi.hasSum.mul_right c)
  refine hs.congr_fun ?_
  intro z
  have hr := radius_pos (z.1+z.2+1)
  unfold rootWeight dualWeight sourceWeight endsWeight massCharge massLength depth
  rw [mul_rpow hc.le (rpow_nonneg hr.le _),← rpow_mul hr.le,rpow_add hr γ (sourcePower R.α),
    show Gain.eta P.ν R.k-γ*(1+δ) = Gain.eta P.ν R.k+γ*(-1-δ) by ring,
    rpow_add hr (Gain.eta P.ν R.k)]
  ring

end Quadratic.Construction
end
end LSV.Calibration.CIR
