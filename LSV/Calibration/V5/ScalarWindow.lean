/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarTransition

/-!
# Scale-free comparison and Gaussian envelopes on the last price band
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


variable {c C R L d θ : ℝ} {w z : Pt}

def strip (R : ℝ) := Icc (3/4*R^2) (2*R^2)
def slab (z : Pt) (r : ℝ) := Icc (z.1-r^2) z.1 ×ˢ Icc (z.2-2*r) (z.2+2*r)
def band (R : ℝ) := Icc (R^2) (2*R^2)

theorem slab_time (hd : d ≤ 1/4) (hd' : 0 < d) (hz : z.1 ∈ band R)
    (hw : w ∈ slab z (d*R)) : w.1 ∈ strip R := by
  have he : d^2 ≤ 1/4 := by nlinarith
  exact ⟨by nlinarith [hz.1,hw.1.1,mul_le_mul_of_nonneg_right he (sq_nonneg R)],
    hw.1.2.trans hz.2⟩

theorem slab_inner {r : ℝ} (hr : 0 < r) (z : Pt) : rect z (r/4) ⊆ slab z r :=
  Set.prod_mono (Icc_subset_Icc_left (by nlinarith))
    (Icc_subset_Icc (by linarith) (by linarith))

def Comparable (a : Field) (R d L θ : ℝ) : Prop :=
  ∀ x : ℝ, ∀ z : Pt, z.1 ∈ band R → ∀ w ∈ slab z (d*R), ∀ u ∈ slab z (d*R),
    R * start a x w ≤ L * (R * start a x u)^θ

theorem comparison_window (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ d L : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < L ∧ ∀ {a T}, Transitions a T c C →
      ∀ R : ℝ, 0 < R → 2*R^2 ≤ T → Comparable a R d L θ := by
  obtain ⟨ε,L,hε,hL,h⟩ := window_comparison 2 hc hC (by positivity : 0 < 2*C) hθ hθ'
  let d := min (1/4:ℝ) (ε/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/4 := min_le_left _ _
  have h₀ : d ≤ ε/4 := min_le_right _ _
  refine ⟨d,L,hd,hd',hL,?_⟩
  intro a T G R hR hT x z hz w hw u hu
  have H := G.scaled hR hT x
  have hr : 0 < R^2 := by positivity
  have hs (v : Pt) (hv : v ∈ slab z (d*R)) : v.1/R^2 ∈ Icc (3/4:ℝ) 2 := by
    have hh := slab_time hd' hd hz hv
    exact ⟨(le_div_iff₀ hr).mpr hh.1,(div_le_iff₀ hr).mpr hh.2⟩
  have ht : |u.1/R^2-w.1/R^2| ≤ ε^2 := by
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    have h₁ : (d*R)^2 ≤ ε^2 * R^2 := by rw [mul_pow]; gcongr; linarith
    exact abs_le.mpr ⟨by linarith [hu.1.1,hw.1.2],by linarith [hw.1.1,hu.1.2]⟩
  have hx : |u.2/R-w.2/R| ≤ ε := by
    rw [← sub_div,abs_div,abs_of_pos hR,div_le_iff₀ hR]
    have h₁ : 4*d*R ≤ ε*R := mul_le_mul_of_nonneg_right (by linarith) hR.le
    exact abs_le.mpr ⟨by linarith [hu.2.1,hw.2.2],by linarith [hw.2.1,hu.2.2]⟩
  simpa only [rescaled,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hR.ne',Prod.mk.eta] using
    h _ _ H _ (hs u hu) _ (hs w hw) _ _ ht hx

def bell (c C R x y : ℝ) := 2*C*exp c * exp (-(c/4)*((y-x)/R)^2)

theorem Transitions.envelope (G : Transitions a T c C)
    (hR : 0 < R) (hT : 2*R^2 ≤ T) (x : ℝ) (hz : z.1 ∈ band R)
    (hd : 0 < d) (hd' : d ≤ 1/4) (hw : w ∈ slab z (d*R)) :
    R * start a x w ≤ bell c C R x z.2 := by
  have hc := G.hc
  have hC := G.hC
  have hs := slab_time hd' hd hz hw
  have hp : 0 < w.1 := lt_of_lt_of_le (by positivity : 0 < 3/4 * R^2) hs.1
  have ht := G.bound 0 w.1 x w.2 le_rfl hp (hs.2.trans hT)
  rw [sub_zero] at ht
  have h₁ : R/2 ≤ √w.1 := Real.le_sqrt_of_sq_le (by nlinarith [hs.1])
  have h₂ : R*(C/√w.1) ≤ 2*C := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < √w.1)]
    nlinarith
  have h₃ : (z.2-x)^2 ≤ 2*(x-w.2)^2 + 4*R^2 := by
    have h₄ : (z.2-w.2)^2 ≤ R^2 := sq_le_sq' (by nlinarith [hw.2.2]) (by nlinarith [hw.2.1])
    nlinarith only [h₄,sq_nonneg (z.2+x-2*w.2),sq_nonneg R]
  have h₅ : (z.2-x)^2/R^2 ≤ 4*((x-w.2)^2/w.1) + 4 := by
    have h₆ := div_le_div_of_nonneg_left (sq_nonneg (x-w.2)) hp hs.2
    rw [div_mul_eq_div_div] at h₆
    have h₇ := (div_le_div_of_nonneg_right h₃ (sq_nonneg R))
    rw [add_div,mul_div_cancel_right₀ _ (by positivity : R^2 ≠ 0)] at h₇
    have h₈ : (x-w.2)^2/2/R^2 = (x-w.2)^2/R^2 / 2 := by ring
    rw [h₈] at h₆
    rw [mul_div_assoc] at h₇
    linarith
  refine (mul_le_mul_of_nonneg_left ht.2 hR.le).trans ?_
  rw [bell,← mul_assoc, mul_assoc (2*C),← exp_add]
  refine mul_le_mul h₂ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  rw [div_pow,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₅ hc.le]

theorem Transitions.local_height (G : Transitions a T c C) (hR : 0 < R)
    (hT : 2*R^2 ≤ T) (x : ℝ) (hz : z.1 ∈ band R) (hd : 0 < d) (hd' : d ≤ 1/4)
    (h : Comparable a R d L θ) :
    ∃ B : ℝ, 0 < B ∧ B ≤ bell c C R x z.2 ∧
      (∀ w ∈ slab z (d*R), start a x w ≤ B/R) ∧
      (∀ w ∈ slab z (d*R), B ≤ L * (R * start a x w)^θ) := by
  let S := (fun w => R * start a x w) '' slab z (d*R)
  have he (v : ℝ) (hv : v ∈ S) : v ≤ bell c C R x z.2 := by
    obtain ⟨w,hw,rfl⟩ := hv
    exact G.envelope hR hT x hz hd hd' hw
  have hb : BddAbove S := ⟨_,he⟩
  have hm : z ∈ slab z (d*R) := ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,
    sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
  have hu : R * start a x z ∈ S := mem_image_of_mem _ hm
  obtain ⟨Q,_,hl⟩ := G.laws x
  have hp := (hl z.1 ⟨(sq_pos_of_pos hR).trans_le hz.1,hz.2.trans hT⟩).pos z.2
  refine ⟨sSup S,(mul_pos hR hp).trans_le (le_csSup hb hu),csSup_le ⟨_,hu⟩ he,?_,?_⟩
  · intro w hw
    exact (le_div_iff₀ hR).mpr ((mul_comm _ _).trans_le (le_csSup hb (mem_image_of_mem _ hw)))
  intro u hu'
  refine csSup_le ⟨_,hu⟩ ?_
  rintro _ ⟨w,hw,rfl⟩
  exact h x z hz w hw u hu'

end
end LSV.Calibration.V5
