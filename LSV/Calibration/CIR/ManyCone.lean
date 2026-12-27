/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyConvergence

/-!
# Lipschitz extension of a homogeneous function to a cone of mass vectors
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {o : ι} {p q : ι → ℝ} {φ : (ι → ℝ) → ℝ} {α : ι → (ι → ℝ) → ℝ}


def cone (a b : ι → ℝ) (o : ι) :=
  {p : ι → ℝ | ∀ i, Chain.cone (a i) (b i) (p i,p o)}

def quot (p : ι → ℝ) (o : ι) (i : ι) := p i / p o

def lift (φ : (ι → ℝ) → ℝ) (o : ι) (p : ι → ℝ) := p o * φ (quot p o)

structure Bounds (a b : ι → ℝ) (L : ℝ) (φ : (ι → ℝ) → ℝ) : Prop where
  pos : 0 < L
  bound : ∀ z ∈ Icc a b, |φ z| ≤ L
  lip : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |φ z-φ w| ≤ L*‖z-w‖

omit [Fintype ι] in
theorem cone_rep (hp : p ∈ cone a b o) :
    ∃ z ∈ Icc a b, ∀ i, p i = z i*p o := by
  choose z hz he using (show ∀ i, ∃ t ∈ Icc (a i) (b i), p i = t*p o from hp)
  exact ⟨z,⟨fun i => (hz i).1,fun i => (hz i).2⟩,he⟩

omit [Fintype ι] in
theorem lift_eq {z : ι → ℝ} (he : ∀ i, p i = z i*p o) :
    lift φ o p = p o * φ z := by
  by_cases h : p o = 0
  · simp [lift,h]
  have hw : quot p o = z := by
    funext i
    rw [quot,he i,mul_div_cancel_right₀ _ h]
  rw [lift,hw]

theorem Bounds.estimate (H : Bounds a b L φ) (hp : p ∈ cone a b o) (hq : q ∈ cone a b o) :
    |lift φ o p-lift φ o q| ≤ L * (2+‖a‖+‖b‖)*‖p-q‖ := by
  obtain ⟨z,hz,he⟩ := cone_rep hp
  obtain ⟨w,hw,hh⟩ := cone_rep hq
  have hw' (i : ι) : |w i| ≤ ‖a‖+‖b‖ := by
    have ha := norm_le_pi_norm a i
    have hb := norm_le_pi_norm b i
    rw [Real.norm_eq_abs] at ha hb
    exact abs_le.mpr ⟨by linarith [hw.1 i,neg_le_abs (a i),norm_nonneg b],
      by linarith [hw.2 i,le_abs_self (b i),norm_nonneg a]⟩
  have hd (i : ι) : |p i-q i| ≤ ‖p-q‖ := norm_le_pi_norm (p-q) i
  have hg : |p o| * ‖z-w‖ ≤ ‖p-q‖+(‖a‖+‖b‖)*‖p-q‖ := by
    rw [← Real.norm_eq_abs,← norm_smul]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Real.norm_eq_abs,
      show p o*(z i-w i)=p i-q i-w i*(p o-q o) by rw [he i,hh i]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (hd i) (mul_le_mul (hw' i) (hd o) (abs_nonneg _) (by positivity))
  rw [lift_eq he,lift_eq hh,
    show p o*φ z-q o*φ w=p o*(φ z-φ w)+(p o-q o)*φ w by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have hl := H.pos
  refine (add_le_add (mul_le_mul_of_nonneg_left (H.lip z hz w hw) (abs_nonneg _))
    (mul_le_mul (hd o) (H.bound w hw) (abs_nonneg _) (norm_nonneg _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hg hl.le]

end Chain.Many
end
end LSV.Calibration.CIR
