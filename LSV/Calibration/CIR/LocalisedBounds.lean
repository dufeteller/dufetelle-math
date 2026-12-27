/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedJacobian

/-!
# Directional versions of both coefficient bounds in (75)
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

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

variable (v : ℕ → ℝ)

variable (a : ℕ)

variable {G : ℝ}


theorem diffMass_bound (hz : U.Values z) (hh : 0 ≤ H)
    (hv : ∀ l, n ≤ l → l ≤ j → U.layer j z/U.layer l z*|v l| ≤ H)
    (hn : n+1 ≤ j) (hi : n+i ≤ j) :
    |(U.diffMass R n i v).value z| ≤ 2*directionFee P j*(Truncated.compareCost P.ν*H) := by
  let f := fun l (_ : ℝ × ℝ) => v l
  let L := U.layer (n+i) z
  have hl : 0 < L := (U.layer_bounds (n+i) hz).1.1
  have hc := Truncated.compare_pos P.ν
  have hd := directionFee_bounds P j
  have he (l) (h₁ : n ≤ l) (h₂ : l ≤ j) :
      |v l| * (L/U.layer l z) ≤ Truncated.compareCost P.ν*H := by
    have hg := U.direction_at n l v (n+i) hz zero_le_one
      (fun r hr hr' => by rw [mul_one]; exact hv r hr hr') hi h₁ h₂
    rwa [mul_one,U.weightedDir_abs _ _ _ hz,mul_comm] at hg
  have hs (l) (h₁ : n ≤ l) (h₂ : l ≤ j) :
      |U.logDir f z l| ≤ Truncated.compareCost P.ν*H/L := by
    rw [logDir,abs_div,abs_of_pos (U.layer_bounds l hz).1.1,le_div_iff₀ hl]
    refine le_trans (le_of_eq ?_) (he l h₁ h₂)
    unfold f; ring
  have ht := U.partial_bound R n i (U.logDir f z) hz hs hn hi
  have ha := he (n+i) (by omega) hi
  change |v (n+i)| * (L/L) ≤ _ at ha
  rw [div_self hl.ne',mul_one] at ha
  change |(U.diffMass R n i (fun l => f l z)).value z| ≤ _
  rw [U.diffMass_value R n i f hz,carried]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos hl]
  refine (add_le_add (mul_le_mul ha (U.kept_le R n i hz) (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left ht hl.le)).trans ?_
  rw [mul_left_comm L,mul_div_cancel₀ _ hl.ne']
  have hm := mul_nonneg hc.le hh
  linarith only [mul_le_mul_of_nonneg_right hd.2.1 hm,
    mul_le_mul_of_nonneg_right (hd.2.2 i (by omega)) hm]

theorem estimate_seventy_five (hz : U.Values z) (hh : 0 ≤ H)
    (hv : ∀ l, n ≤ l → l ≤ n+i+1 → U.layer (n+i+1) z/U.layer l z*|v l| ≤ H) :
    |(U.diffIncrement R n i v).value z| ≤
      4*directionFee P (n+i+1)*(Truncated.compareCost P.ν*H) := by
  let j := n+i+1
  let A := 2*directionFee P j*(Truncated.compareCost P.ν*H)
  have he (l : ℕ) (hl : n+l ≤ j) : |(U.diffMass R n l v).value z| ≤ A :=
    U.diffMass_bound R n l v hz hh hv (by omega) hl
  have ha : |(if i = 0 then Truncated.Test.constant 0 else U.diffMass R n i v).value z| ≤ A := by
    split
    · exact abs_zero.trans_le ((abs_nonneg _).trans (he i (by unfold j; omega)))
    exact he i (by unfold j; omega)
  exact (abs_sub _ _).trans ((add_le_add (he (i+1) (le_refl _)) ha).trans_eq
    (by unfold A j; ring))

theorem estimate_seventy_five_dx (hz : U.Values z) (hh : 0 ≤ H)
    (hs : ∀ l, l ≤ n+i+1 → |U.response l z| ≤ U.slopeLimit (n+i+1) z)
    (hv : ∀ l, n ≤ l → l ≤ n+i+1 →
      U.layer (n+i+1) z/U.layer l z*|v l| * U.slopeLimit (n+i+1) z ≤ H) :
    |(U.diffIncrement R n i v).dx z| ≤
      2*jacobianFee P (n+i+1)*(Truncated.compareCost P.ν*H) := by
  let j := n+i+1
  let A := jacobianFee P j*(Truncated.compareCost P.ν*H)
  have he (l : ℕ) (hl : n+l ≤ j) : |(U.diffMass R n l v).dx z| ≤ A :=
    U.diffMass_slope R n l v hz hh hs hv (by omega) hl
  have ha : |(if i = 0 then Truncated.Test.constant 0 else U.diffMass R n i v).dx z| ≤ A := by
    split
    · exact abs_zero.trans_le ((abs_nonneg _).trans (he i (by unfold j; omega)))
    exact he i (by unfold j; omega)
  exact (abs_sub _ _).trans ((add_le_add (he (i+1) (le_refl _)) ha).trans_eq
    (by unfold A j; ring))
end Quadratic.Construction
end
end LSV.Calibration.CIR
