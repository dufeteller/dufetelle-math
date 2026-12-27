/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedCurrent

/-!
# The two small factors paired with the price error in (76)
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


def scalePrice (P : Parameters) (T : ℝ) (m : ℕ) (b B H : ℝ) :=
  mass T m+2+expense58 P.ν b B H

theorem scale_from_supply (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Budget U.law (fun z => U.scale z^2) (scalePrice P D.T m b B H * U.N) :=
  U.scale_budget (by linarith [R.high] : 1 < b) (expense58_pos P b B H)
    (U.estimate_fifty_eight 0 R h ht)

theorem movementCut_meas : Measurable (U.movementCut n) :=
  measurable_const.inf (U.moving_size_meas n)

theorem movement_budget :
    Budget U.law (fun z => U.movementCut n z^2) ((mass D.T m+1)*(radius (n+1)*U.N)) := by
  obtain ⟨hi,hb⟩ := (U.moving_weight (n+1)).dominate
    ((U.movementCut_meas n).pow_const 2).aestronglyMeasurable (by
      filter_upwards with z
      rw [abs_of_nonneg (sq_nonneg _),← U.movement_sq]
      exact pow_le_pow_left₀ (U.movement_le n).1 (min_le_right _ _) 2)
  exact ⟨hi,(le_abs_self _).trans hb⟩

theorem omega_budget (hm : P.ν ≤ m) :
    Budget U.law (fun z => U.ω n z^2) ((boundaryCost P D.T m*2^decay P)*radius (n+1)^decay P) := by
  rw [mul_assoc,← mul_rpow (by norm_num) (radius_pos _).le,SmoothCut.next,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact U.boundary_budget n hm

variable {w g : Field} {A L J : ℝ}

theorem flux_product (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B)
    (hv : Budget U.law (fun z => (|w z|/1)^(R.k:ℝ)) J)
    (ha : AEStronglyMeasurable w U.law) (hA : 0 < A) (hg : Measurable g)
    (hg' : ∀ᵐ z ∂U.law, g z ∈ Icc (0:ℝ) 1)
    (hs : Budget U.law (fun z => g z^2) (L*A)) :
    Budget U.law (fun z => |w z| * (U.scale z*g z))
      (2*√U.N*A^Gain.delta R.k*(mass D.T m+scalePrice P D.T m b B H+L+J)) := by
  have he (z) : √(U.scale z^2) = U.scale z :=
    sqrt_sq (zero_le_one.trans (U.scale_bounds z).1)
  have hc := Truncated.triple_budget R.large (one_pos.trans_le U.one_le) hA one_pos
    U.one_budget (U.scale_from_supply R h ht) hs hv
    (hg'.mono fun _ hz => ⟨⟨hz.1,hz.2.trans (by norm_num)⟩,sq_nonneg _⟩)
    (by
      simp only [he]
      exact ha.norm.mul (U.scale_meas.mul hg).aestronglyMeasurable)
  simpa only [he,mul_one] using hc
end Quadratic.Construction
end
end LSV.Calibration.CIR
