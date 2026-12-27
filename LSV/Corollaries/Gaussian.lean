/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Costs

/-!
# The decreasing Gaussian Lyapunov function on the real line
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

/-- Every positive exponential rate absorbs a quadratic. -/
theorem square_exp {x ε : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    x^2 ≤ (2/ε)^2 * exp (ε*x) := by
  have hh : x ≤ (2/ε) * exp (ε*x/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith [Real.add_one_le_exp (ε*x/2)]
  have heq : exp (ε*x/2)^2 = exp (ε*x) := by
    rw [pow_two,← Real.exp_add,add_halves]
  simpa only [mul_pow,heq] using pow_le_pow_left₀ hx hh 2

/-- Uniform sub-Gaussian growth of a field over the specified set. -/
def G0 (S : Set Point) (f : Point → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ w ∈ S, |f w| ≤ A * exp (ε*w.2.2^2)

variable {d : Model}

/-- Pointwise value bounds and a common full-measure set for weak derivatives.
The latter may equivalently be obtained by intersecting the sets for a
countable sequence of positive Gaussian exponents tending to zero. -/
structure RealProfile (J : Sections d d.eta) where
  line : d.I = univ
  L : ℝ
  B : ℝ
  Lpos : 0 < L
  Bpos : 0 ≤ B
  diffusion : ∀ w ∈ d.domain, d.eta w ≤ L
  drift : ∀ w ∈ d.domain, w.2.2*d.b w ≤ B*(1+w.2.2^2)
  drift_abs : G0 d.domain d.b
  reciprocal : G0 d.domain (fun w => (d.eta w)⁻¹)
  variance : G0 d.domain d.V
  inverse : G0 d.domain (fun w => (d.V w)⁻¹)
  S : Set Point
  subset : S ⊆ d.domain
  full : ∀ᵐ w ∂volume.restrict d.domain, w ∈ S
  sy : G0 S J.sy
  ry : G0 S J.ry
  ly : G0 S J.ly
  lx : G0 S J.l

namespace Gaussian

def rate (l K t : ℝ) := l * exp (-K*t)
def q (l K t y : ℝ) := rate l K t * (1+y^2)
def U (l K : ℝ) (w : ℝ × ℝ) := exp (q l K w.1 w.2)
def Ut (l K : ℝ) (w : ℝ × ℝ) := -K*q l K w.1 w.2 * U l K w
def Uy (l K : ℝ) (w : ℝ × ℝ) := 2*rate l K w.1*w.2 * U l K w
def Uyy (l K : ℝ) (w : ℝ × ℝ) :=
  (2*rate l K w.1 + (2*rate l K w.1*w.2)^2)*U l K w

variable {l K t y T : ℝ}

theorem pos (hl : 0 < l) (K t : ℝ) : 0 < rate l K t := mul_pos hl (exp_pos _)

theorem sandwich (hl : 0 < l) (hK : 0 ≤ K) (ht : t ∈ Icc 0 T) :
    rate l K T ≤ rate l K t ∧ rate l K t ≤ l := by
  unfold rate
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht.2 (by linarith))) hl.le,
    mul_le_of_le_one_right hl.le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) ht.1))⟩

theorem dt (l K t y : ℝ) :
    HasDerivAt (fun s => U l K (s,y)) (Ut l K (t,y)) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-K)).exp.const_mul l).mul_const (1+y^2)).exp
  unfold Ut U q rate
  convert h using 1
  ring

theorem dy (l K t y : ℝ) :
    HasDerivAt (fun z => U l K (t,z)) (Uy l K (t,y)) y := by
  have h := (((hasDerivAt_pow 2 y).const_add 1).const_mul (rate l K t)).exp
  unfold Uy U q
  convert h using 1
  norm_num
  ring

theorem dyy (l K t y : ℝ) :
    HasDerivAt (fun z => Uy l K (t,z)) (Uyy l K (t,y)) y := by
  have h := ((hasDerivAt_id' y).const_mul (2*rate l K t)).mul (dy l K t y)
  unfold Uyy
  convert h using 1
  · rfl
  simp only [Uy]
  ring

theorem envelope (hl : 0 < l) (hK : 0 ≤ K) {ε : ℝ} (he : 0 < ε) (ht : t ∈ Icc 0 T)
    (y : ℝ) :
    U l K (t,y) + |Ut l K (t,y)| + |Uy l K (t,y)| + |Uyy l K (t,y)| ≤
      ((5+K+4*l)*(2/ε)^2)*exp (ε*U l K (t,y)) := by
  let a := rate l K t
  let u := U l K (t,y)
  have ha : 0 < a := pos hl K t
  have hu : 0 < u := exp_pos _
  have hb : a ≤ l := (sandwich hl hK ht).2
  have hc : a*(1+y^2)+1 ≤ u := add_one_le_exp _
  have hd : a*(1+y^2) ≤ u := by linarith
  have hx : 1 ≤ u := by nlinarith [show 0 ≤ a*(1+y^2) by positivity]
  have h₁ : |2*a*y| ≤ 2*u := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*a)]
    have h : |y| ≤ 1+y^2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y-1),sq_nonneg (y+1)]
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have h₂ : 2*a+(2*a*y)^2 ≤ (2+4*l)*u := by
    have hh : a*y^2 ≤ u := by linarith
    nlinarith [mul_le_mul hh hb ha.le hu.le]
  change u + |(-K*(a*(1+y^2)))*u| + |2*a*y*u| + |(2*a+(2*a*y)^2)*u| ≤ _
  rw [abs_mul, abs_mul (-K),abs_neg,abs_of_nonneg hK,
    abs_of_pos (by positivity : 0 < a*(1+y^2)),abs_of_pos hu,
    abs_mul (2*a*y),abs_of_pos hu,abs_of_pos (by positivity : 0 < (2*a+(2*a*y)^2)*u),mul_assoc]
  refine le_trans (b := (5+K+4*l)*u^2) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hK) hu.le,
      mul_le_mul_of_nonneg_right h₁ hu.le,mul_le_mul_of_nonneg_right h₂ hu.le]
  · have hh := mul_le_mul_of_nonneg_left (square_exp hu.le he) (by positivity : 0 ≤ 5+K+4*l)
    convert hh using 1
    ring

theorem generator {b η B L : ℝ} (hl : 0 < l) (hK : 0 ≤ K) (ht : t ∈ Icc 0 T)
    (hη : 0 < η) (hL : η ≤ L) (hb : y*b ≤ B*(1+y^2))
    (h : K = 2*B + L^2*(1+2*l)) :
    Ut l K (t,y) + b*Uy l K (t,y) + η^2/2*Uyy l K (t,y) ≤ 0 := by
  let a := rate l K t
  have ha : 0 < a := pos hl K t
  have hc : a ≤ l := (sandwich hl hK ht).2
  have hsq := pow_le_pow_left₀ hη.le hL 2
  have hd : η^2*(1+2*a*y^2) ≤ L^2*((1+2*l)*(1+y^2)) := by
    apply mul_le_mul hsq _ (by positivity) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg y)]
  have hratio : -K*(1+y^2) + 2*(y*b) + η^2*(1+2*a*y^2) ≤ 0 := by
    rw [h]; linarith
  have hu : 0 < U l K (t,y) := exp_pos _
  have hh := mul_nonpos_of_nonpos_of_nonneg hratio (mul_pos ha hu).le
  unfold Ut Uy Uyy q
  dsimp only [a] at hh
  convert hh using 1
  ring

end Gaussian

end
end LSV.Interval.Corollaries
