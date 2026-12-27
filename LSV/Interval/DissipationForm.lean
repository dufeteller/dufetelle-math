/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model

/-!
# The correlated quadratic form

The coercivity constant is computed before all finite-dimensional
choices. The separate scalar remainder has the inverse normalized
weight. No pointwise lower bound on that weight is introduced.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem correlation_lower {ρ R : ℝ} (hc : |ρ| ≤ R) (u v : ℝ) :
    (1-R)*(u^2+v^2) ≤ u^2 + 2*ρ*u*v + v^2 := by
  have hh : 0 ≤ (R+ρ)*(u+v)^2 + (R-ρ)*(u-v)^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hc
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))
  linarith

theorem dissipative_form {ρ R : ℝ} (hc : |ρ| ≤ R) (hr : R < 1)
    (u v j k l b : ℝ) :
    -(1/2:ℝ)*(u^2 + 2*ρ*u*v + v^2) + u*(j-k-l) + v*b +
      (1-R)/4*(u^2+v^2) ≤ (3*(j^2+k^2+l^2) + b^2)/(1-R) := by
  have h := sub_pos.mpr hr
  have hu := mul_le_mul_of_nonneg_right (correlation_lower hc u v) h.le
  apply (le_div_iff₀ h).mpr
  linarith [sq_nonneg ((1-R)*u - 2*(j-k-l)),sq_nonneg ((1-R)*v-2*b),
    sq_nonneg (j+k),sq_nonneg (j+l),sq_nonneg (k-l)]

theorem Target.price_error {d : Model} (A : Target d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ x S w : ℝ, |A.ax (t,x)| ≤ A.K → 0 < w →
      ((A.ax (t,x) + d.a (t,x) + d.a (t,x)*S)/(2*sqrt (d.a (t,x)*w)))^2 ≤
        C * ((1+S^2)*w⁻¹) := by
  have h₀ := A.amin_pos
  refine ⟨(1+A.K^2+A.amax^2)/A.amin,by positivity,fun t ht x S w hx hw => ?_⟩
  let a := d.a (t,x)
  let b := A.ax (t,x)
  have ha : 0 < a := h₀.trans_le (A.bounds _ ht x).1
  have ha' : a ≤ A.amax := (A.bounds _ ht x).2
  have hb : b^2 ≤ A.K^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hu := pow_le_pow_left₀ ha.le ha' 2
  have hs : (b+a+a*S)^2 ≤ 4*(1+A.K^2+A.amax^2)*(1+S^2) := by
    linarith [sq_nonneg (b-a),sq_nonneg (b-a*S),sq_nonneg (a-a*S),
      mul_le_mul_of_nonneg_right hu (sq_nonneg S),sq_nonneg S,sq_nonneg (A.K*S),
      sq_nonneg A.K,sq_nonneg A.amax,sq_nonneg (A.amax*S)]
  change ((b+a+a*S)/(2*sqrt (a*w)))^2 ≤ _
  rw [div_pow,mul_pow,Real.sq_sqrt (mul_pos ha hw).le]
  have hv := mul_le_mul_of_nonneg_left (show A.amin ≤ a from (A.bounds _ ht x).1)
    (by positivity : 0 ≤ 4*(1+A.K^2+A.amax^2)*(1+S^2))
  field_simp
  linarith [mul_le_mul_of_nonneg_right hs h₀.le]

end
end LSV.Interval
