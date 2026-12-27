/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.TwoPowers

/-!
# A common envelope on the positive half-line
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
variable {y r q p : ℝ}

/-- The exponential is taken at half the order supplied by the
first two powers. Every fixed real power then costs only a constant. -/
def L (r y : ℝ) := exp (y+y^(-r))

theorem contL (r : ℝ) (hy : 0 < y) : ContinuousAt (L r) y :=
  Real.continuous_exp.continuousAt.comp (continuousAt_id.add (Real.continuousAt_rpow_const y (-r) (Or.inl hy.ne')))

theorem poly_exp (hy : 0 < y) (hq : 0 ≤ q) :
    y^q ≤ exp (q^2) * exp y := by
  rw [← exp_add,rpow_def_of_pos hy,exp_le_exp]
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hy)
  rw [log_sqrt hy.le] at h
  nlinarith [mul_le_mul_of_nonneg_right h hq, sq_nonneg (q-√y),sq_sqrt hy.le]

def Dom (r : ℝ) (f : ℝ → ℝ) := ∃ A : ℝ, 0 < A ∧ ∀ y : ℝ, 0 < y → |f y| ≤ A * L r y

namespace Dom
variable {f g : ℝ → ℝ}

theorem power (hr : 0 < r) (q : ℝ) : Dom r (fun y => y^q) := by
  rcases le_total 0 q with h|h
  · refine ⟨exp (q^2),exp_pos _,fun y hy => ?_⟩
    rw [abs_of_pos (rpow_pos_of_pos hy _)]
    exact (poly_exp hy h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (le_add_of_nonneg_right (rpow_pos_of_pos hy (-r)).le)) (exp_pos _).le)
  refine ⟨exp ((-q/r)^2),exp_pos _,fun y hy => ?_⟩
  have hh := poly_exp (rpow_pos_of_pos hy (-r)) (div_nonneg (neg_nonneg.mpr h) hr.le)
  rw [← rpow_mul hy.le,show -r*(-q/r) = q by field_simp] at hh
  rw [abs_of_pos (rpow_pos_of_pos hy _)]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (le_add_of_nonneg_left hy.le)) (exp_pos _).le)

theorem const_one (r : ℝ) : Dom r (fun _ => 1) :=
  ⟨1,one_pos,fun y hy => by rw [abs_one,one_mul]; exact one_le_exp (by positivity)⟩

theorem add (hf : Dom r f) (hg : Dom r g) : Dom r (fun y => f y + g y) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B,by positivity,fun y hy => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf y hy) (hg y hy))

theorem scale (hf : Dom r f) (c : ℝ) : Dom r (fun y => c*f y) := by
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨(|c|+1)*A,by positivity,fun y hy => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (by linarith) (hf y hy) (abs_nonneg _) (by positivity)

theorem sub (hf : Dom r f) (hg : Dom r g) : Dom r (fun y => f y - g y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem abs (hf : Dom r f) : Dom r (fun y => |f y|) := by
  simpa only [Dom,abs_abs] using hf

end Dom

def total (q p C c y : ℝ) :=
  |W q p y| + |(-C)*W q p y| + |W₁ q p y| + |W₂ q p y| + |c*loss p y|

theorem total_bound (hr : 0 < r) (q p C c : ℝ) : Dom r (total q p C c) := by
  have h : Dom r (W q p) := ((Dom.const_one r).add (Dom.power hr q)).add (Dom.power hr (-p))
  have h₁ : Dom r (W₁ q p) := ((Dom.power hr _).scale q).sub ((Dom.power hr _).scale p)
  have h₂ : Dom r (W₂ q p) := ((Dom.power hr _).scale (q*(q-1))).add
    ((Dom.power hr _).scale (p*(p+1)))
  exact (((h.abs.add (h.scale (-C)).abs).add h₁.abs).add h₂.abs).add
    ((Dom.power hr (-p-1)).scale c).abs

theorem absorb {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (x : ℝ) :
    x ≤ 1/(ε*a) + ε*a*x^2 := by
  have hp := mul_pos he ha
  have hh := sq_nonneg (ε*a*x-1/2)
  have heq : ε*a*(1/(ε*a)) = 1 := by field_simp
  apply le_of_mul_le_mul_left _ hp
  nlinarith

theorem envelope {a ε u : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hy : 0 < y) (hu : a*(y^2+y^(-p)) ≤ u) :
    L (p/2) y ≤ exp (2/(ε*a)) * exp (ε*u) := by
  rw [L,← exp_add,exp_le_exp]
  have hh := absorb ha he (y^(-(p/2)))
  rw [← rpow_two,← rpow_mul hy.le,show -(p/2)*2 = -p by ring] at hh
  rw [show 2/(ε*a) = 1/(ε*a) + 1/(ε*a) by ring]
  linarith [absorb ha he y,mul_le_mul_of_nonneg_left hu he.le]

end Powers

end
end LSV.Interval.Corollaries
