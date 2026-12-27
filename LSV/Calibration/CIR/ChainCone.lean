/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainFlux

/-!
# Absolute continuity of the homogeneous lift, including the vertex of the cone
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

variable {φ α β : ℝ → ℝ} {p q : ℝ × ℝ}


def cone (a b : ℝ) : Set (ℝ × ℝ) := {p | ∃ z ∈ Icc a b, p.1 = z*p.2}

def lift (φ : ℝ → ℝ) (p : ℝ × ℝ) := p.2 * φ (p.1/p.2)

structure Shape (a b L : ℝ) (φ α β : ℝ → ℝ) : Prop where
  pos : 0 < L
  bound : ∀ z ∈ Icc a b, |φ z| ≤ L
  lip : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |φ z-φ w| ≤ L*|z-w|
  da : ∀ z ∈ Icc a b, HasDerivAt φ (α z) z
  db : ∀ z ∈ Icc a b, β z = φ z-z*α z

theorem lift_eq (φ : ℝ → ℝ) (he : p.1 = x*p.2) : lift φ p = p.2 * φ x := by
  by_cases h : p.2 = 0
  · simp [lift,h]
  rw [lift,he,mul_div_cancel_right₀ _ h]

theorem ac_pair (hf : AbsolutelyContinuousOnInterval f c d)
    (hg : AbsolutelyContinuousOnInterval g c d) :
    AbsolutelyContinuousOnInterval (fun t => (f t,g t)) c d := by
  apply squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using Tendsto.add hf hg)
  · exact Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Prod.dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

namespace Shape
variable (H : Shape a b L φ α β)
include H

theorem estimate (hp : p ∈ cone a b) (hq : q ∈ cone a b) :
    |lift φ p-lift φ q| ≤ L * (|p.1-q.1| + (1+(|a|+|b|))*|p.2-q.2|) := by
  obtain ⟨z,hz,he⟩ := hp
  obtain ⟨w,hw,hh⟩ := hq
  have hw' : |w| ≤ |a|+|b| := by
    exact abs_le.mpr ⟨by linarith [hz.1,hw.1,neg_le_abs a,abs_nonneg b],
      by linarith [hw.2,le_abs_self b,abs_nonneg a]⟩
  have hg : |p.2| *|z-w| ≤ |p.1-q.1|+(|a|+|b|)*|p.2-q.2| := by
    rw [← abs_mul,show p.2*(z-w)=p.1-q.1-w*(p.2-q.2) by rw [he,hh]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    gcongr
  rw [lift_eq φ he,lift_eq φ hh,
    show p.2*φ z-q.2*φ w=p.2*(φ z-φ w)+(p.2-q.2)*φ w by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hL := H.pos
  calc
    _ ≤ |p.2| *(L*|z-w|)+|p.2-q.2| *L := by
      exact add_le_add (mul_le_mul_of_nonneg_left (H.lip z hz w hw) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (H.bound w hw) (abs_nonneg _))
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hg hL.le]

theorem ac (hf : AbsolutelyContinuousOnInterval f c d)
    (hg : AbsolutelyContinuousOnInterval g c d) (he : ∀ t ∈ uIcc c d, (f t,g t) ∈ cone a b) :
    AbsolutelyContinuousOnInterval (fun t => lift φ (f t,g t)) c d := by
  have hL := H.pos
  have hl : LipschitzOnWith ⟨L*(2+(|a|+|b|)),by positivity⟩ (lift φ) (cone a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    apply (H.estimate hp hq).trans
    change _ ≤ L*(2+(|a|+|b|))*_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    let r := max |p.1-q.1| |p.2-q.2|
    have hm : |p.1-q.1| ≤ r := le_max_left _ _
    have hn : |p.2-q.2| ≤ r := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ |a|+|b| by positivity)]
  exact hl.comp_absolutelyContinuousOnInterval he (ac_pair hf hg)

theorem derivative (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) (hp : 0 < g t)
    (hz : f t/g t ∈ Icc a b) :
    HasDerivAt (fun s => lift φ (f s,g s)) (α (f t/g t)*x + β (f t/g t)*y) t := by
  rw [H.db _ hz]
  convert hg.mul ((H.da _ hz).comp t (hf.div hg hp.ne')) using 1
  <;> first | rfl | (simp only [Function.comp_apply,Pi.div_apply]; field_simp; ring)

end Shape

end Chain

end
end LSV.Calibration.CIR
