/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTail

/-!
# Estimating the high tail on the first dyadic level crossing
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

theorem low_center (hg : Bdd g) (_ht : 0 < t) (hr : 0 < r)
    (hu : localCost z r g ≤ 8*t*volume.real (rect z r))
    {b : ℝ} (hb : localCost z r (centered b g) ≤ t*volume.real (rect z r)) :
    b^2 ≤ 18*t := by
  have : IsFiniteMeasure (volume.restrict (rect z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z r).measure_lt_top⟩
  have hi := on_compact hg.sq (rect_compact z r)
  have hj := on_compact (hg.center b).sq (rect_compact z r)
  have h := integral_mono (integrable_const (b^2)) ((hi.fun_add hj).const_mul 2)
    (fun w => show b^2 ≤ 2*(g w^2 + centered b g w^2) by
      unfold centered
      nlinarith [sq_nonneg (2*g w-b)])
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add hi hj] at h
  apply le_of_mul_le_mul_left _ (show 0 < volume.real (rect z r) by
    rw [rect_measure _ hr]; positivity)
  unfold localCost at hu hb
  linarith

theorem crossing (hg : Bdd g) (ht : 0 < t) (hr : 0 < r) (he : ε ∈ Ioc (0:ℝ) 1)
    (hl : t*volume.real (rect z r) ≤ localCost z r g)
    (hu : localCost z r g ≤ 8*t*volume.real (rect z r))
    {b : ℝ} (hb : localCost z r (centered b g) ≤ ε*t*volume.real (rect z r)) :
    total (rect z r) g (128*t) ≤ 8*ε*total (rect z r) g (t/2) := by
  have hc := low_center hg ht hr hu (hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left ht.le he.2) measureReal_nonneg))
  have hh (w : Pt) : tail g (128*t) w ≤ 4*centered b g w^2 := by
    unfold tail centered
    split
    · nlinarith [sq_nonneg (g w-2*b)]
    positivity
  have hi := on_compact (hg.center b).sq (rect_compact z r)
  have hw := integral_mono (on_compact (tail_bdd hg (128*t)) (rect_compact z r))
    (hi.const_mul 4) hh
  rw [integral_const_mul] at hw
  have hx := tail_control (rect_compact z r) hg (half_pos ht).le
  have hy : t*volume.real (rect z r) ≤ 2*total (rect z r) g (t/2) := by
    unfold localCost at hl
    linarith
  refine hw.trans ?_
  unfold localCost at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hy he.1.le]

end InteriorLp

end
end LSV.Calibration.CIR
