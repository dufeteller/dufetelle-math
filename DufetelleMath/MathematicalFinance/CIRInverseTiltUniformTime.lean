import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform time-increment bounds for undoing the positive gamma tilt. -/

open Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem nonneg_mul_exp_neg_le_one (x : ℝ) :
    x*Real.exp (-x) ≤ 1 := by
  have he := (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num) : x ≤ x+1).trans
    (by simpa only [add_comm] using Real.add_one_le_exp x)
  exact (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq (by simp [Real.exp_neg])

/-- The multiplier that returns a conjugated state to its moving gamma
pivot is Lipschitz in the tilt on intervals bounded away from zero,
uniformly in the nonnegative factor. -/
theorem cirInverseTilt_multiplier_increment_le {d a b y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (ha : d ≤ a) (hb : d ≤ b) :
    |Real.exp (-a*y/2)-Real.exp (-b*y/2)| ≤ |a-b|/d := by
  let f (z : ℝ) := Real.exp (-z*y/2)
  have hD (z : ℝ) : HasDerivAt f ((-y/2)*f z) z := by
    have H := ((hasDerivAt_id z).const_mul (-y/2)).exp
    convert H using 1
    · funext x
      exact congrArg Real.exp (by change -x*y/2 = (-y/2)*x; ring)
    · dsimp only [f]
      rw [show -y/2*(id z) = -z*y/2 by simp only [id_eq]; ring]
      ring
  have hB (z : ℝ) (hz : z ∈ Ici d) : ‖deriv f z‖ ≤ 1/d := by
    have h := nonneg_mul_exp_neg_le_one (z*y/2)
    rw [(hD z).deriv,norm_mul,Real.norm_of_nonpos (by linarith : -y/2 ≤ 0),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply (le_div_iff₀ hd).mpr
    have hpos : 0 ≤ y/2*f z := mul_nonneg (by positivity) (Real.exp_nonneg _)
    have he : -(z*y/2) = -z*y/2 := by ring
    rw [he] at h
    calc
      _ = (y/2*f z)*d := by ring
      _ ≤ (y/2*f z)*z := mul_le_mul_of_nonneg_left hz hpos
      _ = (z*y/2)*Real.exp (-z*y/2) := by dsimp only [f]; ring
      _ ≤ 1 := h
  have h := (convex_Ici d).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hD z).differentiableAt) hB hb ha
  change |f a-f b| ≤ _
  simpa only [Real.norm_eq_abs,one_div,mul_comm,div_eq_mul_inv,mul_one] using h

/-- On a positive compact tilt interval the derivative in the factor
variable also varies Lipschitz continuously in the tilt. -/
theorem cirInverseTilt_factorDerivative_increment_le
    {d A a b y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (ha : a ∈ Icc d A) (hb : b ∈ Icc d A) :
    |(-a/2)*Real.exp (-a*y/2)-(-b/2)*Real.exp (-b*y/2)| ≤
      (1/2+A/(2*d))*|a-b| := by
  let f (z : ℝ) := Real.exp (-z*y/2)
  have hA : 0 ≤ A := hd.le.trans (ha.1.trans ha.2)
  have hFa : f a ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd.le.trans ha.1)) hy) (by norm_num))
  have hFb : |f a-f b| ≤ |a-b|/d := cirInverseTilt_multiplier_increment_le hd hy ha.1 hb.1
  have hs : (-a/2)*f a-(-b/2)*f b = (-(a-b)/2)*f a+(-b/2)*(f a-f b) := by ring
  rw [hs]
  calc
    _ ≤ |(-(a-b)/2)*f a|+|(-b/2)*(f a-f b)| := abs_add_le _ _
    _ = |a-b|/2*f a + b/2*|f a-f b| := by
      rw [abs_mul,abs_mul,abs_div,abs_div,abs_neg,abs_neg,
        abs_of_nonneg (show 0 ≤ f a from Real.exp_nonneg _),
        abs_of_nonneg (hd.le.trans hb.1),abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ |a-b|/2*1 + A/2*(|a-b|/d) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hFa (by positivity))
        (mul_le_mul (div_le_div_of_nonneg_right hb.2 (by norm_num)) hFb (abs_nonneg _) (by positivity))
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
