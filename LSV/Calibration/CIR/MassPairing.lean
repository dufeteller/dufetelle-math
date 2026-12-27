/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassTransfer

/-!
# The five contributions to the localised pairing before choosing the length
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


def massCharge (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J δ l N : ℝ) (n i : ℕ) :=
  changeCharge R T m J * l^(-1-δ) * radius (n+i+1)^Gain.eta P.ν R.k * √N +
  (leadCharge P u T m b B H J * radius (n+i+1)^(decay P * Gain.delta R.k) * √N +
    tailCharge R u T m B H J * directionFee P i *
      radius (n+i+1)^(Gain.delta R.k-R.α) * N^Gain.dual R.k) +
  2*l*(sourceFee R u (n+i+1)*scalePrice P T m b B H *
    radius (n+i+1)^Truncated.sourcePower R.α * N) + (edgeCost P T m+3)*1*l

theorem localPair_charge (hm : P.ν ≤ m) (h : U.Supply b H)
    (ht : Budget U.law (U.toll R.k) B) (hr : U.MassResolutions R δ J)
    (hl : l ∈ Ioc (0:ℝ) 1) :
    |U.localPair R n i| ≤ massCharge R D.H.hi D.T m B H J δ l U.N n i := by
  obtain ⟨j,hj⟩ := U.trimming R n i (U.massFlux_int R n i hm h ht) hl.1
  obtain ⟨Q,a,e,hd,hu⟩ := hr n i j l hl
  have hp := hl.1
  obtain ⟨hi,h₁⟩ := U.estimate_seventy_six_time R n i hm (by positivity : 0 < l^(-1-δ))
    hd.timeCost (trim_meas D.T j (LogApprox.meas_part a (1,0))).aestronglyMeasurable
  obtain ⟨hx,h₂⟩ := U.estimate_seventy_six_flux R n i hm h ht hd.priceCost
    (trim_meas D.T j (LogApprox.meas_part e (0,1))).aestronglyMeasurable
  have hs := (U.estimate_seventy_four R n i h ht).scale (by positivity : 0 ≤ 2*l)
  have he : AEStronglyMeasurable (fun z => trim D.T j e z*U.massSource R n i z) U.law :=
    ((trim_meas D.T j hd.smooth.continuous.measurable).mul
      (U.massSource_meas R n i)).aestronglyMeasurable
  obtain ⟨he',h₃⟩ := hs.dominate he (ae_of_all _ fun z => by
    rw [abs_mul,trim,abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (Gate.keep_bound ..)).trans (hd.small z))
      (abs_nonneg _))
  have hw : Integrable U.burden U.law := (U.estimate_fifty_eight 0 R h ht).integrable
  have hv := U.mass_transfer R n i hw hp hd hj hu hi hx he'
  unfold Dynamic.Tuning.Transfer at hv
  unfold massCharge
  rw [abs_le] at hv h₁ h₂ h₃ ⊢
  constructor <;> linarith only [hv,h₁,h₂,h₃]

end Quadratic.Construction
end
end LSV.Calibration.CIR
