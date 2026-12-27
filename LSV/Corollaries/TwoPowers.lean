/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.PositiveData

/-!
# Combining both powers before estimating the generator
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
variable {y p q : ℝ}

def W (q p y : ℝ) := 1+y^q+y^(-p)
def W₁ (q p y : ℝ) := q*y^(q-1) - p*y^(-p-1)
def W₂ (q p y : ℝ) := q*(q-1)*y^(q-1-1) + p*(p+1)*y^(-p-1-1)
def loss (p y : ℝ) := y^(-p-1)

theorem one (hy : 0 < y) : 1 ≤ W q p y :=
  (le_add_of_nonneg_right (rpow_pos_of_pos hy q).le).trans
    (le_add_of_nonneg_right (rpow_pos_of_pos hy (-p)).le)

theorem large (hy : 0 < y) : y^q ≤ W q p y :=
  (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (rpow_pos_of_pos hy (-p)).le)

theorem small (hy : 0 < y) : y^(-p) ≤ W q p y :=
  le_add_of_nonneg_left (by positivity)

theorem deriv₁ (q p : ℝ) (hy : 0 < y) : HasDerivAt (W q p) (W₁ q p y) y := by
  have hh (r : ℝ) := Real.hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')
  convert ((hh q).const_add 1).add (hh (-p)) using 1
  · rfl
  · unfold W₁; ring

theorem deriv₂ (q p : ℝ) (hy : 0 < y) : HasDerivAt (W₁ q p) (W₂ q p y) y := by
  have hh (r : ℝ) := Real.hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')
  convert ((hh (q-1)).const_mul q).sub ((hh (-p-1)).const_mul p) using 1
  · rfl
  · unfold W₂; ring

theorem action (b s q p c : ℝ) (hy : 0 < y) :
    b*W₁ q p y + (s*√y)^2/2*W₂ q p y + c*loss p y =
      (q*(b+(q-1)*s^2/2))*y^(q-1) + (p*((p+1)*s^2/2-b)+c)*loss p y := by
  unfold W₁ W₂ loss
  rw [mul_pow,sq_sqrt hy.le,Real.rpow_sub_one hy.ne' (q-1),
    Real.rpow_sub_one hy.ne' (-p-1)]
  field_simp
  ring

theorem monotone_tail (hp : 0 < p) (hq : 2 ≤ q) (hpq : p ≤ q) (hy : 1 ≤ y) :
    0 ≤ W₁ q p y := by
  have h := rpow_le_rpow_of_exponent_le hy (by linarith : -p-1 ≤ q-1)
  exact sub_nonneg.mpr (mul_le_mul hpq h (rpow_nonneg (by linarith) _) (by linarith))

theorem direct_bound (hq : 2 ≤ q) (hy : 0 < y) :
    (1+y)*y^(q-1) ≤ 2*W q p y := by
  have h : y^(q-1) ≤ W q p y := by
    rcases le_total y 1 with h|h
    · exact (rpow_le_one hy.le h (by linarith)).trans (one hy)
    exact (rpow_le_rpow_of_exponent_le h (by linarith : q-1 ≤ q)).trans (large hy)
  have he : y*y^(q-1) = y^q := by rw [Real.rpow_sub_one hy.ne']; field_simp
  rw [add_mul,one_mul,he]
  linarith [large (q := q) (p := p) hy]

theorem inverse_bound {δ : ℝ} (hd : 0 < δ) (hy : δ ≤ y) :
    (1+y)*loss p y ≤ (1+1/δ)*W q p y := by
  have h := hd.trans_le hy
  have hb : (1+y)/y ≤ 1+1/δ := by
    rw [add_div,div_self h.ne',add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le hd hy) _
  rw [loss,Real.rpow_sub_one h.ne',← mul_div_assoc,mul_comm (1+y),mul_div_assoc,mul_comm]
  exact mul_le_mul hb (small h) (by positivity) (by positivity)

end Powers

namespace PositiveProfile
open Powers
variable {d : Model} {s : Point → ℝ} {J : Sections d s} {ν γ ω : ℝ}
  (H : PositiveProfile J ν γ ω)

include H

/-- All estimates below this radius use the same price and time for b and s. -/
theorem local_gain {p : ℝ} (hp : 0 < p) (hi : p < ν-1) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ w ∈ d.domain, w.2.2 < δ →
      p*((p+1)*s w^2/2-d.b w)+c ≤ 0 := by
  obtain ⟨r,hr,hr'⟩ := exists_between (by linarith : p+1 < ν)
  obtain ⟨δ,hd,hδ⟩ := H.feller r hr'
  let a := H.c / 2^H.lam
  have ha : 0 < a := div_pos H.cpos (by positivity)
  have hgap : 0 < r-(p+1) := by linarith
  refine ⟨p*(r-(p+1))*a^2/2,min δ 1,by positivity,by positivity,min_le_right _ _,?_⟩
  intro w hw hy
  have hs := pow_le_pow_left₀ ha.le (H.noise_floor hw (lt_min_iff.mp hy).2.le) 2
  have hh := hδ w hw (lt_min_iff.mp hy).1
  linarith [mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_left hs (mul_pos hp hgap).le]

/-- Clipping the *argument* of the linear expression at large y uses
only the one-sided upper bound and the sign of the combined derivative. -/
theorem combined {q p : ℝ} (hq : 2 ≤ q) (hp : 0 < p) (hpq : p ≤ q)
    (hi : p < ν-1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w ∈ d.domain,
      d.b w*W₁ q p w.2.2 + d.eta w^2/2*W₂ q p w.2.2 + c*loss p w.2.2 ≤ C*W q p w.2.2 := by
  obtain ⟨c,δ,hc,hδ,hδ',hg⟩ := H.local_gain hp hi
  let A := q*(H.C+(q-1)*H.C^2/2)
  let B := p*((p+1)*H.C^2/2 + 2*H.C)+c
  have hC := H.Cpos
  have hq' : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A*2+B*(1+1/δ),c,by positivity,hc,fun w hw => ?_⟩
  let y := w.2.2
  let b := if y ≤ 1 then d.b w else H.C*(1+y)
  have hy : 0 < y := H.ypos hw
  have hd : d.b w * W₁ q p y ≤ b * W₁ q p y := by
    dsimp only [b]
    split
    · exact le_rfl
    · rename_i h
      exact mul_le_mul_of_nonneg_right (H.drift _ hw) (monotone_tail hp hq hpq (le_of_not_ge h))
  have hb : b ≤ H.C*(1+y) := by
    dsimp only [b]
    split
    · exact H.drift _ hw
    · exact le_rfl
  have hb' : -(2*H.C) ≤ b := by
    dsimp only [b]
    split
    · rename_i h
      exact (abs_le.mp (H.drift_local hw h)).1
    · exact (by linarith : -(2*H.C) ≤ 0).trans (by positivity)
  have hs : s w^2 ≤ H.C^2*(1+y) := H.noise_bound hw
  have hd₁ : q*(b+(q-1)*s w^2/2) ≤ A*(1+y) := by
    unfold A
    linarith [mul_le_mul_of_nonneg_left hb hq'.le,
      mul_le_mul_of_nonneg_left hs (mul_pos hq' hq₁).le]
  have hd₂ : p*((p+1)*s w^2/2-b)+c ≤ B*(1+y) := by
    unfold B
    linarith [mul_le_mul_of_nonneg_left hb' hp.le,
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ p*(p+1)),
      show 0 ≤ p*H.C*y by positivity,show 0 ≤ c*y by positivity]
  refine (add_le_add_left (add_le_add_left hd _) _).trans ?_
  rw [H.diffusion _ hw,action _ _ _ _ _ hy,add_mul (A*2)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right hd₁ (rpow_pos_of_pos hy _).le).trans ?_
    rw [mul_assoc A (1+y),mul_assoc A 2]
    exact mul_le_mul_of_nonneg_left (direct_bound hq hy) hA.le
  rcases lt_or_ge y δ with h|h
  · have hb0 : b = d.b w := by simp [b,h.le.trans hδ']
    rw [hb0]
    exact (mul_nonpos_of_nonpos_of_nonneg (hg w hw h) (rpow_pos_of_pos hy _).le).trans
      (mul_nonneg (by positivity) (zero_le_one.trans (one hy)))
  refine (mul_le_mul_of_nonneg_right hd₂ (rpow_pos_of_pos hy _).le).trans ?_
  rw [mul_assoc B (1+y),mul_assoc B (1+1/δ)]
  exact mul_le_mul_of_nonneg_left (inverse_bound hδ h) hB.le

end PositiveProfile

end
end LSV.Interval.Corollaries
