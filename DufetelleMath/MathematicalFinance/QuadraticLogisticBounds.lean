/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Uniform spatial bounds for the logistic weights in the prescribed price mixture. -/

namespace DufetelleMath.MathematicalFinance

noncomputable section

private def tail (a b x : ℝ) : ℝ := Real.exp (-(a+b*x^2))

/-- A logistic weight with a quadratic log odds in the centered price coordinate. -/
def quadraticLogisticWeight (a b x : ℝ) : ℝ := (1 + tail a b x)⁻¹

private theorem tail_pos (a b x : ℝ) : 0 < tail a b x := Real.exp_pos _

private theorem tail_hasDerivAt (a b x : ℝ) :
    HasDerivAt (tail a b) (-(2*b*x)*tail a b x) x := by
  have hh := (((((hasDerivAt_id x).pow 2).const_mul b).const_add a).neg).exp
  convert hh using 1
  · rfl
  · simp only [tail,id_eq,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    ring

private theorem logistic_pos (a b x : ℝ) : 0 < quadraticLogisticWeight a b x :=
  inv_pos.mpr (add_pos zero_lt_one (tail_pos a b x))

private theorem logistic_le_one (a b x : ℝ) : quadraticLogisticWeight a b x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact le_add_of_nonneg_right (tail_pos a b x).le

private theorem tail_mul_logistic_le_one (a b x : ℝ) : tail a b x * quadraticLogisticWeight a b x ≤ 1 := by
  change tail a b x * (1+tail a b x)⁻¹ ≤ 1
  rw [← div_eq_mul_inv, div_le_one (add_pos zero_lt_one (tail_pos a b x))]
  exact le_add_of_nonneg_left zero_le_one

/-- Exact first derivative of the logistic weight. -/
theorem quadraticLogisticWeight_hasDerivAt (a b x : ℝ) :
    HasDerivAt (quadraticLogisticWeight a b)
      (2*b*x*Real.exp (-(a+b*x^2))*(quadraticLogisticWeight a b x)^2) x := by
  change HasDerivAt _ (2*b*x*tail a b x*(quadraticLogisticWeight a b x)^2) x
  have hden : 1 + tail a b x ≠ 0 := (add_pos zero_lt_one (tail_pos a b x)).ne'
  have h := ((tail_hasDerivAt a b x).const_add 1).inv hden
  convert h using 1
  · rfl
  · unfold quadraticLogisticWeight
    rw [inv_pow]
    ring

private theorem tail_mul_quadratic_le {a b x : ℝ} :
    b*x^2*tail a b x ≤ Real.exp (-a) := by
  have h := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one : b*x^2 ≤ 1 + b*x^2).trans
    (Real.add_one_le_exp _ |> (by simpa [add_comm] using ·))) (tail_pos a b x).le
  have hE : Real.exp (b*x^2) * tail a b x = Real.exp (-a) := by
    unfold tail
    rw [← Real.exp_add]
    congr 1
    ring
  exact h.trans_eq hE

private theorem tail_le {a b x : ℝ} (hb : 0 ≤ b) : tail a b x ≤ Real.exp (-a) :=
  Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hb (sq_nonneg x)])

/-- Uniform first-derivative bound for nonnegative quadratic coefficient. -/
theorem abs_deriv_quadraticLogisticWeight_le (a b x : ℝ) (hb : 0 ≤ b) :
    |deriv (quadraticLogisticWeight a b) x| ≤ 4*Real.sqrt b*Real.exp (-a) := by
  let c := Real.sqrt b
  let e := tail a b x
  let w := quadraticLogisticWeight a b x
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcs : c^2 = b := Real.sq_sqrt hb
  have hcx : c * |x| ≤ 1+b*x^2 := by
    have hs : (c * |x|)^2 = b*x^2 := by rw [mul_pow,hcs,sq_abs]
    nlinarith only [sq_nonneg (c * |x| - 1/2), hs]
  have hbe : b * |x| * e ≤ c*(2*Real.exp (-a)) := by
    calc
      _ = c*((c * |x|)*e) := by rw [← hcs]; ring
      _ ≤ c*((1+b*x^2)*e) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcx (tail_pos a b x).le) hc
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hc
        rw [add_mul,one_mul,two_mul]
        exact add_le_add (tail_le hb) (tail_mul_quadratic_le (a := a) (b := b) (x := x))
  rw [(quadraticLogisticWeight_hasDerivAt a b x).deriv]
  change |2*b*x*e*w^2| ≤ _
  rw [abs_mul,abs_pow,abs_of_pos (logistic_pos a b x),abs_mul,abs_of_pos (tail_pos a b x),
    abs_mul,abs_mul, abs_of_nonneg hb, abs_of_nonneg zero_le_two]
  have hw : w^2 ≤ 1 := by simpa using pow_le_pow_left₀ (logistic_pos a b x).le (logistic_le_one a b x) 2
  calc
    _ ≤ 2*b * |x| * e*1 := mul_le_mul_of_nonneg_left hw (by have he : 0 < e := tail_pos a b x; positivity)
    _ = 2*(b * |x| * e) := by ring
    _ ≤ 2*(c*(2*Real.exp (-a))) := mul_le_mul_of_nonneg_left hbe zero_le_two
    _ = _ := by dsimp only [c]; ring

private theorem quadraticLogisticWeight_deriv_two (a b x : ℝ) :
    deriv (deriv (quadraticLogisticWeight a b)) x =
      (2*b-4*b^2*x^2)*tail a b x*(quadraticLogisticWeight a b x)^2 +
        8*b^2*x^2*(tail a b x)^2*(quadraticLogisticWeight a b x)^3 := by
  have he : deriv (quadraticLogisticWeight a b) =
      fun y => 2*b*y*tail a b y*(quadraticLogisticWeight a b y)^2 :=
    funext (fun y => (quadraticLogisticWeight_hasDerivAt a b y).deriv)
  rw [he]
  have hA : HasDerivAt (fun y => 2*b*y) (2*b) x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (2*b)
  have hW : HasDerivAt (quadraticLogisticWeight a b)
      (2*b*x*tail a b x*(quadraticLogisticWeight a b x)^2) x := quadraticLogisticWeight_hasDerivAt a b x
  have h := ((hA.mul (tail_hasDerivAt a b x)).mul (hW.pow 2)).deriv
  change deriv ((fun y => 2*b*y) * tail a b * (quadraticLogisticWeight a b)^2) x = _
  rw [h]
  simp only [Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  ring

/-- A uniform second spatial derivative bound, valid on the whole line. -/
theorem abs_deriv_two_quadraticLogisticWeight_le (a b x : ℝ) (hb : 0 ≤ b) :
    |deriv (deriv (quadraticLogisticWeight a b)) x| ≤ 14*b*Real.exp (-a) := by
  let e := tail a b x
  let w := quadraticLogisticWeight a b x
  have he : 0 < e := tail_pos a b x
  have hw : 0 < w := logistic_pos a b x
  have hww : w^2 ≤ 1 := by simpa using pow_le_pow_left₀ hw.le (logistic_le_one a b x) 2
  have hwE : e*w ≤ 1 := tail_mul_logistic_le_one a b x
  have hT : e ≤ Real.exp (-a) := tail_le hb
  have hQ : b*x^2*e ≤ Real.exp (-a) := tail_mul_quadratic_le
  rw [quadraticLogisticWeight_deriv_two]
  change |(2*b-4*b^2*x^2)*e*w^2 + 8*b^2*x^2*e^2*w^3| ≤ _
  have hLeft : |(2*b-4*b^2*x^2)*e*w^2| ≤ 6*b*Real.exp (-a) := by
    rw [abs_mul,abs_pow,abs_of_pos hw,abs_mul,abs_of_pos he]
    have hdiff : |2*b-4*b^2*x^2| ≤ 2*b+4*b^2*x^2 := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_of_nonneg (show 0 ≤ 2*b by positivity),
        abs_of_nonneg (show 0 ≤ 4*b^2*x^2 by positivity)]
    calc
      _ ≤ (2*b+4*b^2*x^2)*e*1 := mul_le_mul (mul_le_mul_of_nonneg_right hdiff he.le)
        hww (sq_nonneg _) (by positivity)
      _ = 2*b*e + (4*b)*(b*x^2*e) := by ring
      _ ≤ 2*b*Real.exp (-a) + (4*b)*Real.exp (-a) := add_le_add
        (mul_le_mul_of_nonneg_left hT (by positivity)) (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ = _ := by ring
  have hRight : |8*b^2*x^2*e^2*w^3| ≤ 8*b*Real.exp (-a) := by
    rw [abs_of_nonneg (show 0 ≤ 8*b^2*x^2*e^2*w^3 by positivity)]
    calc
      _ = (8*b)*(b*x^2*e)*((e*w)*w^2) := by ring
      _ ≤ (8*b)*Real.exp (-a)*(1*1) := mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity))
        (mul_le_mul hwE hww (sq_nonneg _) zero_le_one) (by positivity) (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith only [hLeft,hRight])

end
end DufetelleMath.MathematicalFinance
