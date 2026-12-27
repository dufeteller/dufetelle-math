/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreySelection

/-!
# Spatial oscillation at the top face controlled by smaller spatial increments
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


namespace Budget
variable (H : Budget U h x y M)
include H

theorem near {z : ℝ} (hz : z = x ∨ z = y)
    (ht : t ∈ Icc (-(h^2)) 0)
    (hw : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, |U.u (t,a)-U.u (t,b)| ≤ 2*M)
    (hc : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, |a-b| ≤ h/64 → |U.u (0,a)-U.u (0,b)| ≤ K) :
    |U.u (0,z)-U.u (t,z)| ≤ K + 131074*M := by
  have hh := H.length
  have he := H.span
  have hj : z ∈ Icc x y := by rcases hz with rfl|rfl <;> constructor <;> linarith
  obtain ⟨l,hl,hr,hn⟩ : ∃ l, x ≤ l ∧ l+h/64 ≤ y ∧ z ∈ Icc l (l+h/64) := by
    rcases hz with rfl|rfl
    · exact ⟨z,le_rfl,by linarith,le_rfl,by linarith⟩
    exact ⟨z-h/64,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨a,ha,ha'⟩ := H.endpoint (a := l) (b := l+h/256) hl (by linarith) (by linarith)
  obtain ⟨b,hb,hb'⟩ := H.endpoint (a := l+3*h/256) (b := l+h/64) (by linarith) hr (by linarith)
  have hl' : h/128 ≤ b-a := by linarith [hb.1,ha.2]
  have hp : a < b := by linarith
  have hs : Icc a b ⊆ Icc x y := Icc_subset_Icc (hl.trans ha.1) (hb.2.trans hr)
  have hu := past (x := z) (M := K) (K := 2*M) U ht (by nlinarith [H.unit]) hp.le
    (fun w h => hc z hj w (hs h) (abs_le.mpr
      ⟨by linarith [hn.1,h.2,hb.2],by linarith [hn.2,h.1,ha.1]⟩))
    (fun w h => hw z hj w (hs h))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [hu,ha',hb',mul_le_mul_of_nonneg_right hl' H.positive.le]

theorem reduce (hc : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y,
    |a-b| ≤ h/64 → |U.u (0,a)-U.u (0,b)| ≤ K) :
    |U.u (0,x)-U.u (0,y)| ≤ 2*K + 262150*M := by
  obtain ⟨t,ht,hw⟩ := H.slice
  have hx := H.near (Or.inl rfl) ht hw hc
  have hy := H.near (Or.inr rfl) ht hw hc
  have hl : x ≤ y := by linarith [H.length,H.span]
  have hm := hw x ⟨le_rfl,hl⟩ y ⟨hl,le_rfl⟩
  rw [abs_sub_comm] at hy
  linarith only [abs_sub_le (U.u (0,x)) (U.u (t,x)) (U.u (0,y)),
    abs_sub_le (U.u (t,x)) (U.u (t,y)) (U.u (0,y)),hx,hm,hy]

end Budget

end Morrey

end
end LSV.Calibration.CIR
