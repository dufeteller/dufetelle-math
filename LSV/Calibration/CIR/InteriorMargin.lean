/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorPatches

/-!
# Time and price margins for the interior estimate, including the terminal date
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

variable {S : Set Pt} {D F : Field} {δ C : ℝ}

variable {W : Strip S}

variable {Q : Set Pt} {η : ℝ}


/-- The time margin may stop at the last observation date. -/
structure Margin (z : Pt) (R η : ℝ) (Q S : Set Pt) : Prop where
  inner : MeasurableSet Q
  outer : IsCompact S
  size : Q ⊆ rect z R
  padding : ∀ w ∈ Q, ∀ v : Pt, v.1 ≤ z.1 → |w.1-v.1| ≤ η^2 → |w.2-v.2| ≤ η → v ∈ S

theorem Margin.fits (h : Margin z R η Q S) {y : Pt} (hr : 0 < r)
    (hu : 2*(16*r) ≤ η) (hs : rect y r ⊆ rect z R)
    (hn : (rect y r ∩ Q).Nonempty) : rect (origin y (16*r)) (16*r) ⊆ S := by
  obtain ⟨w,⟨⟨ht,hT⟩,⟨hx,hX⟩⟩,hw⟩ := hn
  have hy : y ∈ rect y r :=
    ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
  have hy' := (hs hy).1.2
  have hd := pow_le_pow_left₀ (by positivity) hu 2
  rintro v ⟨⟨ha,hb⟩,⟨hc,he⟩⟩
  simp only [origin] at ha hb hc he
  refine h.padding w hw v (hb.trans hy') (abs_le.mpr ?_) (abs_le.mpr ?_)
  · constructor <;> nlinarith [sq_nonneg r]
  constructor <;> linarith

theorem core_margin : Margin (0,0) (1/4) (1/2) core (box 1) := by
  refine ⟨(cylinder_compact _).measurableSet,box_compact _,?_,?_⟩
  · simp [core,V5.Parabolic.cylinder,time,space,rect]
  rintro w ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ v ht hu hx
  obtain ⟨hi,hj⟩ := abs_le.mp hu
  obtain ⟨hk,hl⟩ := abs_le.mp hx
  exact ⟨⟨by linarith,ht⟩,by constructor <;> linarith⟩

theorem power_estimate (hm : 0 < m) (M L : ℝ) (hk : 0 ≤ K) (hp : 1 < p)
    (hr : 0 < R) (hη : 0 < η) :
    ∃ B > (0:ℝ), ∀ {z Q S} {W : Strip S} {A D F}, Margin z R η Q S →
      Local m M L K W A D F →
      moment Q W.g p ≤ B*(moment S W.u p + moment S F p) := by
  obtain ⟨δ,hδ,C,hC,h⟩ := window_bound hm M hk hp
  obtain ⟨n,hu,hl,he⟩ := choose_rad hr hδ L hη
  let r := rad R n
  have hp' : 0 ≤ p := by linarith
  have hh : 0 < r := rad_pos hr n
  let B := C*(1/(16*r))^p
  have hb : 0 < B := by unfold B; positivity
  refine ⟨(2*R^3)*(B/(2*r^3)),by positivity,?_⟩
  intro z Q S W A D F H H'
  rw [mul_assoc (2*R^3),div_mul_eq_mul_div]
  refine by_patches hr n H.inner H.size W.bg hp' (mul_nonneg hb.le
    (add_nonneg (moment_pos ..) (moment_pos ..))) ?_
  intro y hy hn
  have hv := patch H' H.outer hp' h hC (by positivity : 0 < 16*r) hu hl (H.fits hh he hy hn)
  rw [show 16*r*(1/16) = r by ring] at hv
  exact hv

theorem interior_all (hm : 0 < m) (M L : ℝ) (hK : 0 ≤ K) (hp : 1 < p) :
    ∃ C > 0, ∀ {U : Flow} {A D F : Field}, Regular m M L U A → Bdd F → Equation K U A D F →
      moment core U.g p ≤ C*(moment (box 1) U.u p + moment (box 1) F p) := by
  obtain ⟨C,hC,h⟩ := power_estimate hm M L hK hp (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (0:ℝ) < 1/2)
  exact ⟨C,hC,fun H hf he => h core_margin (H.localize hf he)⟩

end InteriorLp

end
end LSV.Calibration.CIR
