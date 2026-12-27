/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyTrace

/-!
# Selecting time slices and endpoints from the same rectangle budget
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}


def cell (h x y : ℝ) := Icc (-(h^2)) 0 ×ˢ Icc x y

structure Budget (U : Flow) (h x y M : ℝ) : Prop where
  length : 0 < h
  unit : h ≤ 1
  span : y-x = h
  positive : 0 < M
  grad : (∫ z in cell h x y, |U.g z|) ≤ h^2*M
  flux : (∫ z in cell h x y, |U.v z|) ≤ h^2*M

namespace Budget
variable (H : Budget U h x y M)
include H

theorem slice :
    ∃ t ∈ Icc (-(h^2)) 0, ∀ a ∈ Icc x y, ∀ b ∈ Icc x y,
      |U.u (t,a)-U.u (t,b)| ≤ 2*M := by
  have hi : Integrable (fun z => |U.g z|)
      ((volume.restrict (Icc (-(h^2)) 0)).prod (volume.restrict (Icc x y))) :=
    (U.bg.integrable measurable_id).abs
  have hh := H.grad
  unfold cell at hh
  erw [← show (volume.restrict (Icc (-(h^2)) 0)).prod (volume.restrict (Icc x y)) = _ from Measure.prod_restrict _ _,integral_prod _ hi] at hh
  have hm := H.positive
  have hp := H.length
  obtain ⟨t,ht,he⟩ := small_value (a := -(h^2)) (b := 0) (M := 2*M)
    hi.integral_prod_left (hh.trans_lt (by nlinarith [mul_pos (sq_pos_of_pos hp) hm]))
    (by nlinarith)
  exact ⟨t,ht,fun _ ha _ hb => (line_cost U ha hb t).trans he⟩

theorem endpoint (hl : x ≤ a) (hr : b ≤ y) (hw : h/256 ≤ b-a) :
    ∃ z ∈ Icc a b, trace U h z ≤ 512*h*M := by
  have hi : Integrable (fun z => |U.v z|)
      ((volume.restrict (Icc (-(h^2)) 0)).prod (volume.restrict (Icc x y))) :=
    (U.bv.integrable measurable_id).abs
  have ht : IntegrableOn (trace U h) (Icc x y) := hi.integral_prod_right
  have hh := H.flux
  unfold cell at hh
  erw [← show (volume.restrict (Icc (-(h^2)) 0)).prod (volume.restrict (Icc x y)) = _ from Measure.prod_restrict _ _,integral_prod_symm _ hi] at hh
  have hs := Icc_subset_Icc hl hr
  have hu := setIntegral_mono_set ht (ae_of_all _ fun z => integral_nonneg fun _ => abs_nonneg _)
    (ae_of_all _ fun _ hz => hs hz)
  have hp := H.length
  have hm := H.positive
  apply small_value (ht.mono_set hs) _ (by linarith)
  refine (hu.trans hh).trans_lt ?_
  nlinarith only [mul_le_mul_of_nonneg_right hw (mul_pos hp hm).le,mul_pos (sq_pos_of_pos hp) hm]

end Budget

end Morrey

end
end LSV.Calibration.CIR
