/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedFluxBudget

/-!
# The price derivative estimate of (76) with explicit powers of scale and energy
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


def leadCharge (P : Parameters) (u T : ℝ) (m : ℕ) (b B H J : ℝ) :=
  2*fluxLead P u*(mass T m+scalePrice P T m b B H+boundaryCost P T m*2^decay P+J)

def tailCharge (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J : ℝ) :=
  2*fluxTail R u*(mass T m+scalePrice P T m b B H+(mass T m+1)+J)

theorem estimate_seventy_six_flux {J : ℝ} {w : Field} (hm : P.ν ≤ m)
    (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B)
    (hv : Budget U.law (fun z => (|w z|/1)^(R.k:ℝ)) J)
    (ha : AEStronglyMeasurable w U.law) :
    Integrable (fun z => w z*U.massFlux R n i z) U.law ∧
    |∫ z, w z*U.massFlux R n i z ∂U.law| ≤
      leadCharge P D.H.hi D.T m b B H J * radius (n+i+1)^(decay P * Gain.delta R.k) * √U.N +
      tailCharge R D.H.hi D.T m B H J * directionFee P i *
        radius (n+i+1)^(Gain.delta R.k-R.α) * U.N^Gain.dual R.k := by
  have hr := radius_pos (n+i+1)
  have hn := one_pos.trans_le U.one_le
  have hf := fluxTail_pos R D.H.hi
  have hd := one_pos.trans_le (directionFee_bounds P i).1
  have h₁ := U.flux_product R h ht hv ha (rpow_pos_of_pos hr (decay P)) (U.ω_meas (n+i))
    (U.paid_values.mono fun _ hz => (U.ω_bounds _ hz).1) (U.omega_budget _ hm)
  have h₂ := U.flux_product R h ht hv ha (mul_pos hr hn) (U.movementCut_meas (n+i))
    (ae_of_all _ fun _ => U.movement_le _) (U.movement_budget _)
  have hc := (h₁.scale (fluxLead_pos P D.H.hi).le).add (h₂.scale
    (by positivity : 0 ≤ fluxTail R D.H.hi * directionFee P i * radius (n+i+1)^(-R.α)))
  obtain ⟨hi,hb⟩ := hc.dominate (ha.mul (U.massFlux_meas R n i).aestronglyMeasurable) (by
    filter_upwards [U.estimate_seventy_three R n i] with z hz
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_eq (by ring))
  refine ⟨hi,hb.trans_eq ?_⟩
  rw [← rpow_mul hr.le,mul_rpow hr.le hn.le,sub_eq_add_neg, rpow_add hr,
    show Gain.dual R.k = 1/2+Gain.delta R.k by unfold Gain.dual Gain.delta; ring,
    rpow_add hn,← sqrt_eq_rpow]
  unfold leadCharge tailCharge
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
