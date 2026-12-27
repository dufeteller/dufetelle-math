/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorPatch

/-!
# Uniform dyadic covering with a measurable inner set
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


theorem descend_fixed (hr : 0 < R) (n : ℕ) (h : 0 < ∫ w in rect z R, f w) :
    ∃ y : Pt, rect y (rad R n) ⊆ rect z R ∧ 0 < ∫ w in rect y (rad R n), f w := by
  induction n with
  | zero => exact ⟨z,by simp [rad],by simpa [rad] using h⟩
  | succ n ih =>
    obtain ⟨y,hy,hh⟩ := ih
    obtain ⟨x,hx,hx'⟩ := positive_child (rad_pos hr n) hh
    rw [show rad R (n+1) = rad R n/2 by unfold rad; rw [pow_succ]; ring]
    exact ⟨x,hx.trans hy,hx'⟩

theorem marked (hq : MeasurableSet Q) (hf : Bdd f) (hp : 0 ≤ p) (hr : 0 < r)
    (z : Pt) (b : ℝ) :
    (∫ w in rect z r, Q.indicator (fun x => |f x|^p) w - b) =
      moment (rect z r ∩ Q) f p - 2*r^3*b := by
  have hi := on_compact (power_bdd hf hp) (rect_compact z r)
  have he := on_compact (Bdd.const b) (rect_compact z r)
  rw [integral_sub (hi.indicator hq) he,setIntegral_indicator hq,setIntegral_const,
    smul_eq_mul,rect_measure _ hr]
  rfl

theorem by_patches (hr : 0 < R) (n : ℕ) (hq : MeasurableSet Q) (hs : Q ⊆ rect z R)
    (hf : Bdd f) (hp : 0 ≤ p) (hb : 0 ≤ B)
    (h : ∀ y, rect y (rad R n) ⊆ rect z R → (rect y (rad R n) ∩ Q).Nonempty →
      moment (rect y (rad R n)) f p ≤ B) :
    moment Q f p ≤ (2*R^3)*(B/(2*(rad R n)^3)) := by
  let b := B/(2*(rad R n)^3)
  have hk := rad_pos hr n
  have he : 2*(rad R n)^3*b = B := mul_div_cancel₀ _ (by positivity)
  by_contra! hh
  have hu : 0 < ∫ w in rect z R, Q.indicator (fun x => |f x|^p) w - b := by
    rw [marked hq hf hp hr,inter_eq_right.mpr hs]
    exact sub_pos.mpr hh
  obtain ⟨y,hy,hi⟩ := descend_fixed hr n hu
  rw [marked hq hf hp hk,he] at hi
  have hn : (rect y (rad R n) ∩ Q).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,moment,setIntegral_empty,zero_sub] at hi
    linarith
  exact (not_lt.mpr ((moment_mono (rect_compact y _) inter_subset_left hf hp).trans
    (h y hy hn))) (sub_pos.mp hi)

end InteriorLp

end
end LSV.Calibration.CIR
