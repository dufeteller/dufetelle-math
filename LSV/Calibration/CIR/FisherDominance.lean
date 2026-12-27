/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShellEstimates

/-!
# Reducing the Fisher estimates to linear bounds for three convolutions
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}


def fee (κ B : ℝ) := 8*B^4/κ^3 + 16*B^2/κ

theorem fee_nonneg (hk : 0 < κ) (B : ℝ) : 0 ≤ fee κ B := by unfold fee; positivity

structure Dominated (κ B M U W p X XX V R : ℝ) : Prop where
  lower : κ*M ≤ p
  gradient : |X| ≤ B*U
  velocity : ∃ b ≥ κ, |V-b*R| ≤ B*W
  curvature : ∃ d ≥ κ, |XX-d*V| ≤ B*W

theorem Dominated.estimates {B M U W p X XX V R H : ℝ}
    (h : Dominated κ B M U W p X XX V R) (hk : 0 < κ) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hu : U^4 ≤ 8*M^3*H) (hw : W^2 ≤ 16*M*H) :
    Estimates κ p X XX V R (fee κ B * H) := by
  have hp := (mul_nonneg hk.le hm).trans h.lower
  have hg {g : ℝ} (ha : |g| ≤ B*W) : g^2 ≤ p*(fee κ B*H) := by
    refine (sq_le_sq.mpr (ha.trans (le_abs_self _))).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hw (sq_nonneg B)).trans ?_
    have hl : 16*B^2/κ ≤ fee κ B := le_add_of_nonneg_left (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul h.lower
      (mul_le_mul_of_nonneg_right hl hh) (by positivity) hp)
    field_simp
  obtain ⟨b,hb,hv⟩ := h.velocity
  obtain ⟨d,hd,hc⟩ := h.curvature
  refine ⟨hp,mul_nonneg (fee_nonneg hk B) hh,?_,⟨b,hb,hg hv⟩,⟨d,hd,hg hc⟩⟩
  have ha := pow_le_pow_left₀ (abs_nonneg _) h.gradient 4
  rw [Even.pow_abs (by decide : Even 4),mul_pow] at ha
  refine (ha.trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans ?_
  have hl : 8*B^4/κ^3 ≤ fee κ B := le_add_of_nonneg_right (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul (pow_le_pow_left₀ (by positivity) h.lower 3)
    (mul_le_mul_of_nonneg_right hl hh) (by positivity) (by positivity))
  field_simp

theorem shell_estimates (hδ : 0 < δ) (hk : 0 < κ) {B p X XX V R : ℝ} {x : ℝ}
    (hi : Integrable (fun y => source q (t,y)) (Q t : Measure ℝ))
    (h : Dominated κ B (base δ Q (t,x)) (small δ q (t,x)) (large δ q (t,x)) p X XX V R) :
    Estimates κ p X XX V R (fee κ B * expense δ q (t,x)) :=
  h.estimates hk (base_nonneg hδ Q _) (expense_nonneg hδ q _)
    (small_bound q hδ hi x) (large_bound q hδ hi x)

end Fisher

end
end LSV.Calibration.CIR
