/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingSupport

/-!
# Simultaneous control of derivatives up to the finest active scale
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


def slopeCharge (P : Parameters) := SmoothCut.C P.ν * Truncated.compareCost P.ν

theorem slopeCharge_pos (P : Parameters) : 0 < slopeCharge P :=
  mul_pos (SmoothCut.pos _) (Truncated.compare_pos _)

def slopeLimit (j : ℕ) (z : ℝ × ℝ) :=
  √(slopeCharge P*U.X z*(U.M z/U.layer j z)/radius j)

theorem slope_limits : ∀ᵐ z ∂U.law, ∀ j l : ℕ, l ≤ j →
    |U.response l z| ≤ U.slopeLimit j z := by
  filter_upwards [U.paid_values,ae_all_iff.mpr U.response_bound] with z hz hs j l hl
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  have hh := (Truncated.compare_layers Q hl).2
  rw [he,he] at hh
  have h₁ := radius_pos l
  have h₂ := radius_pos j
  have h₃ := (U.layer_bounds l hz).1.1
  have h₄ := (U.layer_bounds j hz).1.1
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hc := SmoothCut.pos P.ν
  have ho := Truncated.compare_pos P.ν
  have he' : (radius l*U.layer l z)⁻¹ ≤
      Truncated.compareCost P.ν / (radius j*U.layer j z) := by
    field_simp at hh ⊢
    linarith only [hh]
  rw [slopeLimit,← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  refine (hs l).trans ?_
  rw [U.biased_eq l hz.fibre,slopeCharge]
  convert mul_le_mul_of_nonneg_left he'
    (show 0 ≤ SmoothCut.C P.ν*U.X z*U.M z by positivity) using 1 <;> field_simp

def productFee (P : Parameters) (i : ℕ) :=
  2+(i:ℝ)*(stepLimit P*(Bin.K*2))

theorem productFee_pos (P : Parameters) (i : ℕ) : 0 < productFee P i := by
  have := stepLimit_pos P
  have := one_pos.trans_le Bin.K_one
  unfold productFee
  positivity

theorem kept_slope (hz : U.Values z)
    (hs : ∀ l : ℕ, l ≤ j → |U.response l z| ≤ U.slopeLimit j z)
    (hn : n+1 ≤ j) (hi : n+i ≤ j) :
    |(U.kept R n i).dx z| ≤ productFee P i*U.slopeLimit j z := by
  have hp : 0 ≤ U.slopeLimit j z := sqrt_nonneg _
  have hk := one_pos.trans_le Bin.K_one
  have hq := stepLimit_pos P
  induction i with
  | zero =>
    simp only [kept,logStep,Truncated.Test.sub,logTest,productFee,Nat.cast_zero,zero_mul,add_zero]
    exact (abs_sub _ _).trans ((add_le_add (hs _ hn) (hs _ (by omega))).trans_eq (two_mul _).symm)
  | succ i ih =>
    let u := n+i+1
    have hu : u ≤ j := hi
    have hg : |(U.windowArg R n u).dx z| ≤ 2*U.slopeLimit j z := by
      simp only [windowArg,Truncated.Test.sub,Truncated.Test.constant,logTest,sub_zero]
      exact (abs_sub _ _).trans ((add_le_add (hs _ hu) (hs _ (by omega))).trans_eq (two_mul _).symm)
    have hv : |(U.windowTest R n u).dx z| ≤ Bin.K*(2*U.slopeLimit j z) := by
      rw [windowTest,Truncated.Test.apply,abs_mul]
      exact mul_le_mul (Truncated.clip_deriv _) hg (abs_nonneg _) hk.le
    rw [kept,Truncated.Test.mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
      (U.window_bound R n _)).trans (ih (by omega)))
      (mul_le_mul (U.kept_le R n i hz) hv (abs_nonneg _) hq.le)).trans_eq ?_
    rw [productFee,productFee,Nat.cast_succ]; ring

theorem discarded_slope (hz : U.Values z)
    (hs : ∀ l : ℕ, l ≤ n+i+1 → |U.response l z| ≤ U.slopeLimit (n+i+1) z) :
    |(U.discarded R n i).dx z| ≤ 2*productFee P (n+i+1)*U.slopeLimit (n+i+1) z := by
  have ht (l : ℕ) (h : n+l ≤ n+i+1) :
      |(U.kept R n l).dx z| ≤ productFee P (n+i+1)*U.slopeLimit (n+i+1) z := by
    apply (U.kept_slope R n l hz hs (by omega) h).trans
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    have := stepLimit_pos P
    have := one_pos.trans_le Bin.K_one
    unfold productFee
    gcongr
    omega
  exact (abs_sub _ _).trans ((add_le_add (ht i (by omega))
    (ht (i+1) (by omega))).trans_eq (by ring))
end Quadratic.Construction
end
end LSV.Calibration.CIR
