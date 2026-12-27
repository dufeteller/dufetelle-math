/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftParts
import LSV.Calibration.CIR.FluxInterpolation

/-!
# Uniform relative moment of a flux increment, at a nonzero displacement
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band scoreCost measurable_scoreCost)
open Flux (radius radius_pos radius_le)
namespace Morrey

variable {T p R d s B M L τ e x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z : Pt} {a f g J : Field} {n : ℕ}

variable {D : V5.Data} {P : PriceDensity D.T Q} {δ : ℝ}


def shiftCost (s d p M B : ℝ) := 3 * multiplier s d ^ p * (M+B)

theorem shift_bound (H : V5.Target D) (hQ : PriceEquation D.a D.T Q)
    (hp : 1 < p) (hs : 0 < s) (hd : 0 < d) (hM : 0 < M) (hB : 0 < B)
    (hτ : 0 < τ) (hT : 2*τ ≤ D.T) (he : |e| ∈ Ioc (0:ℝ) 1)
    (hi : PairBounds D.T (2*p) s d M Q P.q (Score.J D P))
    (hR : 0 < R) (hu : |e| ≤ R)
    (hc : DensityWindow.Admissible (2*p-1) (√τ) R B P.q) :
    bandCost τ p P.q (increment (e*√τ) (raw (D := D) P)) ≤
      ENNReal.ofReal (shiftCost s d p M B * |e|^(s*p) * τ^(1-p/2)) := by
  obtain ⟨j,hl,hj⟩ := bracket he
  let r := remainder (D := D) P s d τ j
  let g := scaledSlope Q (Score.J D P) s d τ j
  let x := e*√τ
  let A := ENNReal.ofReal ((M+B)*τ^(1-p/2))
  have hr : Measurable r := residual_meas hQ.1 (Score.measurable P) P.measurable
  have hg : Measurable g := scaled_meas hQ.1 (Score.measurable P)
  have hf : Measurable (raw (D := D) P) := P.measurable.mul (Score.measurable P)
  have hx : |x| ≤ R*√τ := by
    rw [show x = e*√τ from rfl,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hu (sqrt_nonneg _)
  obtain ⟨h₁,h₂⟩ := hi τ hτ hT j
  have h₃ : bandCost τ p P.q (translateX x r) ≤ A :=
    shifted_band hτ hT hR hB hM hc hr h₁ hx
  have h₄ : bandCost τ p P.q r ≤ A := by
    have hh := shifted_band hτ hT hR hB hM hc hr h₁
      (x := 0) (by rw [abs_zero]; positivity)
    rw [show translateX 0 r = r by funext z; simp [translateX]] at hh
    exact hh
  have h₅ : bandCost τ p P.q (segment x g) ≤ A := by
    refine segment_band hp hτ hT hg fun u ht => shifted_band hτ hT hR hB hM hc hg h₂ ?_
    rw [abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hx
  have hm := multiplier_pos hs hd
  refine (triple_band (zero_lt_one.trans hp) (by positivity) P.measurable
    (show Measurable (increment x (raw (D := D) P)) from (translate_meas hf x).sub hf)
    (translate_meas hr x) hr (segment_meas hg x) (split_increment H hQ hs hd hτ hT he.1 hl hj)
    h₃ h₄ h₅).trans_eq ?_
  unfold A shiftCost
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_rpow hm.le (by positivity),← rpow_mul (abs_nonneg _)]
  congr 1
  ring

end Morrey

end
end LSV.Calibration.CIR
