/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingSlope

/-!
# Spatial integration by parts for the part discarded by one factor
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


def toll63 (P : Parameters) (j : ℕ) := (2*productFee P j)^2*slopeCharge P

theorem toll63_pos (P : Parameters) (j : ℕ) : 0 < toll63 P j :=
  mul_pos (sq_pos_of_pos (mul_pos two_pos (productFee_pos _ _))) (slopeCharge_pos _)

theorem estimate_sixty_three : ∀ᵐ z ∂U.law,
    let j := n+i+1
    let d := (U.crossingSet R n j).indicator (fun z => U.service j z/radius j) z
    0 ≤ d ∧ (U.J z*(U.discarded R n i).dx z)^2 ≤ U.X z*(toll63 P j*d) := by
  filter_upwards [U.paid_values,U.slope_limits] with z hz hs
  let j := n+i+1
  have hh := U.discarded_slope R n i hz (hs j)
  have he := (U.layer_bounds j hz).1.1
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have ht := productFee_pos P j
  have hr := radius_pos j
  have hc := slopeCharge_pos P
  dsimp only
  by_cases hw : z ∈ U.crossingSet R n j
  · rw [indicator_of_mem hw,service]
    refine ⟨by change 0 ≤ (1+U.J z^2)*U.M z/U.layer j z/radius j; positivity,?_⟩
    have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,slopeLimit,sq_sqrt (by
      change 0 ≤ slopeCharge P*U.X z*(U.M z/U.layer j z)/radius j; positivity)] at hu
    rw [mul_pow,toll63]
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
    have h₀ : 0 ≤ (2*productFee P j)^2*slopeCharge P*U.X z*(U.M z/U.layer j z)/radius j :=
      by positivity
    unfold j at h₀
    simp only [div_eq_mul_inv] at h₀ ⊢
    linarith only [h₀]
  rw [indicator_of_notMem hw,(U.discarded_support R n i hz hw).2]
  simp

def droppedTerm (n i : ℕ) := ∫ z, U.β z*(U.discarded R n i).value z ∂U.law

theorem discarded_L2 : MemLp (U.discarded R n i).value 2 U.law := by
  have hm := (U.discarded R n i).measurable
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((U.one_budget.integrable.const_mul ((2*stepLimit P)^2)).mono'
      (hm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [U.paid_values] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_one,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (U.discarded_le R n i hz) 2

theorem dropped_square (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    let j := n+i+1
    (-2*U.droppedTerm R n i)^2 ≤ U.N*(toll63 P j*(charge64 R B H*
      radius j^surplus b R.α R.k*U.N^R.exponent)) := by
  let j := n+i+1
  have hi := U.estimate_sixty_four R n j h ht
  have hh := hi.scale (toll63_pos P j).le
  have ha := U.estimate_sixty_three R n i
  have hu := integral_product_bound U.energy_budget.1.integrable hh.integrable
    (U.J_meas.mul (U.discarded R n i).slope).aestronglyMeasurable (by
      filter_upwards [ha] with z hz
      exact ⟨U.energy.row_positive _ _,mul_nonneg (toll63_pos P j).le hz.1,hz.2⟩)
  have hw : Integrable U.burden U.law := (U.estimate_fifty_eight 0 R h ht).integrable
  have hf := U.discarded_L2 R n i
  have he := U.parts (U.discarded_good R n i hw)
    ((U.flux_L2 hw).integrable_mul hf) ((U.F.paid_score U.score).integrable_mul hf) hu.1
  dsimp only
  rw [droppedTerm,← he]
  exact hu.2.trans (mul_le_mul U.energy_budget.1.upper hh.upper
    (integral_nonneg_of_ae (ha.mono fun _ hz => mul_nonneg (toll63_pos P j).le hz.1))
      (zero_le_one.trans U.one_le))
end Quadratic.Construction
end
end LSV.Calibration.CIR
