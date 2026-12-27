/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDescent
import LSV.Calibration.CIR.InteriorCrossing

/-!
# Tail inequality on a box with a measurable exceptional set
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

variable {E : Set Pt}

def excess (g : Field) (E : Set Pt) (ε t : ℝ) : Field := fun z =>
  tail g (128*t) z - 8*ε*tail g (t/2) z - E.indicator (fun _ => 8*t) z

theorem excess_integral (hg : Bdd g) (he : MeasurableSet E) (z : Pt) (r ε t : ℝ) :
    (∫ w in rect z r, excess g E ε t w) =
      total (rect z r) g (128*t) - 8*ε*total (rect z r) g (t/2) -
        8*t*volume.real (rect z r ∩ E) := by
  have : IsFiniteMeasure (volume.restrict (rect z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z r).measure_lt_top⟩
  have hi := on_compact (tail_bdd hg (128*t)) (rect_compact z r)
  have hj := (on_compact (tail_bdd hg (t/2)) (rect_compact z r)).const_mul (8*ε)
  unfold excess total
  erw [integral_sub (hi.fun_sub hj) ((integrable_const (8*t)).indicator he),integral_sub hi hj,
    integral_const_mul,setIntegral_indicator he,setIntegral_const,smul_eq_mul,mul_comm _ (8*t)]

theorem excess_small (he : 0 < ε) (ht : 0 < t) (E : Set Pt) (w : Pt)
    (hw : g w^2 ≤ 128*t) : excess g E ε t w ≤ 0 := by
  have hh : 0 ≤ E.indicator (fun _ => 8*t) w := indicator_nonneg (fun _ _ => by positivity) _
  rw [excess,show tail g (128*t) w = 0 by simp [tail,not_lt.mpr hw]]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg (by positivity)
    (tail_range ..).1)).trans hh)

theorem tail_level (hg : Bdd g) (hc : Continuous g) (ht : 0 < t)
    (hr : 0 < r) (hr' : r ≤ 1) (hu : localCost z r g ≤ 8*t*volume.real (rect z r))
    (hε : ε ∈ Ioc (0:ℝ) 1) (he : MeasurableSet E) (he' : volume E ≠ ∞)
    (hs : ∀ y s, 0 < s → s ≤ r → rect y s ⊆ rect z r → ¬ rect y s ⊆ E →
      ∃ b, localCost y s (centered b g) ≤ ε*t*volume.real (rect y s)) :
    total (rect z r) g (128*t) ≤
      8*ε*total (rect z r) g (t/2) + 8*t*volume.real E := by
  have hn : (∫ w in rect z r, excess g E ε t w) ≤ 0 := by
    refine le_of_not_gt fun hf => ?_
    obtain ⟨y,s,hp,hl,hy,h₁,h₂,h₃⟩ := descent hg hc ht hr hr' hu
      (excess_small hε.1 ht E) hf
    rw [excess_integral hg he] at h₁
    by_cases hw : rect y s ⊆ E
    · rw [inter_eq_left.mpr hw] at h₁
      have hh : total (rect y s) g (128*t) ≤ localCost y s g :=
        integral_mono (on_compact (tail_bdd hg _) (rect_compact y s))
          (on_compact hg.sq (rect_compact y s)) (fun w => (tail_range ..).2)
      linarith only [h₁,hh,h₃,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hε.1.le)
        (total_pos (rect y s) g (t/2))]
    obtain ⟨b,hb⟩ := hs y s hp hl hy hw
    linarith only [h₁,crossing hg ht hp hε h₂ h₃ hb,
      mul_nonneg (by positivity : 0 ≤ 8*t) (measureReal_nonneg (μ := volume) (s := rect y s ∩ E))]
  rw [excess_integral hg he] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left
    (measureReal_mono (inter_subset_right (s := rect z r)) he') (by positivity : 0 ≤ 8*t)]

end InteriorLp

end
end LSV.Calibration.CIR
