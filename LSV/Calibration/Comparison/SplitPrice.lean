/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Scalar estimates for splitting the two price primitives
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.SplitPrice

/-- Each resolvent pays the same principal pairing. The zeroth order
error of the first one vanishes. -/
theorem split_identity (w F J u v r s l : ℝ) :
    (-(F-u+u)*J + (1-1)*u*(J-r)) +
      (w-1)*(-(F-l*v+v)*J+(1-l)*v*(J-l*s)) =
      -w*F*J + (w-1)*l*(l-1)*v*s := by ring

/-- Pointwise dual estimate for the sum of the two adjoints. -/
theorem adjoint_square {a b w : ℝ} (hw : 0 ≤ w) :
    (a + w*b)^2 ≤ (1+w)*(a^2 + w*b^2) := by
  linarith [mul_nonneg hw (sq_nonneg (a-b))]

/-- Estimate for the actual shifted dual weight. -/
theorem dual_shift {a b w e : ℝ} (hw : 0 ≤ w) (he : 0 < e) :
    (a+b)^2 / (1+w) ≤ (1+e)*(a^2 + b^2/(w+e)) := by
  have hp : 0 < w+e := by positivity
  have hq : 0 < 1+w := by positivity
  field_simp
  linarith [sq_nonneg ((w+e)*a-b),
    mul_nonneg (mul_nonneg he.le hw)
      (add_nonneg (mul_nonneg hp.le (sq_nonneg a)) (sq_nonneg b))]

/-- Add a small constant to the second weight only for the contraction
estimate. No extra price-flux term is introduced. -/
theorem shifted_cost {X Y Z D e : ℝ} (he : 0 ≤ e)
    (hx : X ≤ D + e*Z) (hz : Z ≤ 4*Y) (hy : Y ≤ D) :
    X ≤ (1+4*e)*D := by
  linarith [mul_le_mul_of_nonneg_left hz he, mul_le_mul_of_nonneg_left hy he]

/-- The gap survives the extra contraction loss. -/
theorem choose_loss {k : ℝ} (hk : k^2 < 1) :
    ∃ e : ℝ, 0 < e ∧ k^2*(1+4*e) < 1 := by
  refine ⟨(1-k^2)/4, by linarith, ?_⟩
  linarith [sq_pos_of_ne_zero (show 1-k^2 ≠ 0 by linarith)]

/-- The small-mean side is paid for by the bounded inverse of the
Euler transform. Here N is the flux cost, M the positive mean, A the
annulus lower bound and X the transformed price cost. -/
theorem annulus_cost {M N A X C : ℝ} (hm : 0 < M) (hc : 0 ≤ C)
    (hn : M*N ≤ C*A) (ha : A ≤ M*X) : N ≤ C*X := by
  apply le_of_mul_le_mul_left _ hm
  linarith [mul_le_mul_of_nonneg_left ha hc]


/-- The endpoint retains the principal square with coefficient one. -/
theorem critical_trace {P X l u A S K d : ℝ}
    (hs : S = l+u)
    (hp : P = X + (l^2+u^2)/2 + S*A*l - S^2*K/4)
    (hg : d*(1+A)^2 ≤ (1+A)^2-2*A^2-K) :
    X + (l+(A-1)*S/2)^2 + d*(1+A)^2*S^2/4 ≤ P := by
  rw [hp, show u = S-l by linarith]
  linarith [mul_le_mul_of_nonneg_right hg (sq_nonneg S)]

/-- Only the upper derivative energy is needed. -/
theorem upper_primitive {u b L X : ℝ} (hb : b^2 ≤ L*X) :
    (u-b)^2 ≤ 2*u^2+2*L*X := by
  linarith [sq_nonneg (u+b)]

/-- A logarithmic tail bound suffices at the small-mean annulus. -/
theorem log_annulus {p L C : ℝ} (hl : 0 < L)
    (hb : p^2*L ≤ C) (hc : 16*C ≤ L) : p ≤ 1/4 := by
  have h : p^2 ≤ (1/4 : ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  linarith [sq_nonneg (p-1/4)]


/-- Numerator of twice the log potential after clearing p + b. -/
theorem log_potential_identity (p b n : ℝ) :
    p+n-1-(2-n+b)*(p+b) =
    (n-1)*(p+1)-b*(p+2-n+b) := by ring

/-- A slope small compared to the inward margin preserves dissipation. -/
theorem log_potential {p b n : ℝ} (hp : 1 < p) (hn : 1 < n)
    (hb : 0 ≤ b) (hu : b ≤ 1) (hs : 4*b ≤ n-1) :
    (n-1)*(p+1)/2 ≤ p+n-1-(2-n+b)*(p+b) := by
  rw [log_potential_identity]
  linarith [mul_nonneg hb (show 0 ≤ p+n-b by linarith),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ p+1 by linarith)]

/-- Differentiating the weight in the mixed pairing. -/
theorem log_derivative_cost {h L b : ℝ} (hh : 0 ≤ h) (hl : 0 < L)
    (hs : h ≤ b*L) : h^2/L ≤ b*h := by
  apply (div_le_iff₀ hl).2
  linarith [mul_le_mul_of_nonneg_left hs hh]

/-- Price and boundary costs are absorbed in opposite directions. -/
theorem log_closure {u v P J c d A B R S t : ℝ}
    (ht : 0 ≤ t) (hp : 0 ≤ P) (hj : 0 ≤ J)
    (h₁ : u+c*P ≤ A*J+R) (h₂ : v+d*J ≤ B*P+S)
    (hx : t*B ≤ c) (hy : A ≤ t*d) :
    u+t*v ≤ R+t*S := by
  linarith [mul_le_mul_of_nonneg_left h₂ ht,
    mul_le_mul_of_nonneg_right hx hp, mul_le_mul_of_nonneg_right hy hj]


/-- The derivative of the split weight after conjugation. -/
theorem cutoff_slope (s t z u : ℝ) :
    (s-t)*z + (-(s+t)*z+(s-t)*u) = (s-t)*u-2*t*z := by ring

/-- Scalar form of the past resolvent cancellation. -/
theorem cutoff_resolvent {f a b c p : ℝ} (h : (p-1)*c = a-b) :
    (f-p*b)+(p-1)*(a-p*c) = f-a := by
  rw [show a = (p-1)*c+b by linarith]
  ring

/-- Lower reserve on the portion below half the scale. -/
theorem cutoff_reserve {n w : ℝ} (hn : 1 ≤ n) (hw : w ≤ 1/4) :
    3*(n-1)/4 ≤ (n-1)*(1-w) := by
  linarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hw)]

/-- Absorb the lower mixed pairing in the first factor potential. -/
theorem cutoff_absorb {c : ℝ} (hc : 0 < c) (x z : ℝ) :
    2*x*z ≤ c*z^2 + x^2/c := by
  have h : 2*x*z - c*z^2 ≤ x^2/c := by
    apply (le_div_iff₀ hc).2
    linarith [sq_nonneg (x-c*z)]
  linarith


/-- The mixture may vary measurably from section to section. -/
theorem mixture_flux (m n t u v : ℝ) :
    n*u-m*v = (t*m+(1-t)*n)*(u-v)+(n-m)*(t*u+(1-t)*v) := by
  ring

/-- Decomposition of the mixed flux with reciprocal square roots. -/
theorem mixture_cross (a b t u v : ℝ) :
    a*u-b*v = ((1-t)*a+t*b)*(u-v)+(a-b)*(t*u+(1-t)*v) := by
  ring

/-- The mixed coefficient does not increase the correlation loss. -/
theorem mixture_square {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (a b : ℝ) :
    ((1-t)*a+t*b)^2 ≤ (1-t)*a^2+t*b^2 := by
  linarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]

/-- Small effective mean, ordered original means. -/
theorem mixture_tail {m n h : ℝ} (hh : 0 < h) (hm : m ≤ h/2)
    (hn : h ≤ n) : h*(m+n) ≤ 6*(n-m)^2 := by
  have ha : m+n ≤ 3*(n-m) := by linarith
  have hb : h ≤ 2*(n-m) := by linarith
  linarith [mul_le_mul_of_nonneg_left ha hh.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ n-m by linarith)]

/-- Change from the CDF mixing parameter to the probability parameter. -/
theorem mixture_reweight {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (hu : s ≤ 1) :
    let t := s*b/((1-s)*a+s*b)
    t*a = s*(t*a+(1-t)*b) := by
  have hd : 0 < (1-s)*a+s*b := by
    rcases lt_or_eq_of_le hu with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
        (mul_nonneg hs hb.le)
    · subst s
      simpa using hb
  dsimp
  field_simp
  <;> ring


/-- Lower primitive cancellation after the product rule.
Here r is the derivative of the rescaled primitive, u its derivative. -/
theorem profile_lower (v h r u a : ℝ) :
    v*h*(u+r) = (v*h*u+v*a*r)-v*(a-h)*r := by ring

/-- Derivative plus integrable remainder in the mixed distribution. -/
theorem profile_mixed (b db r dr : ℝ) :
    b*(dr+r) = (db*r+b*dr)+(b-db)*r := by ring

/-- Weighted product rule at a positive restart exponent. -/
theorem profile_restart (b db f df s : ℝ) :
    b*(df+s*f) = (db*f+b*df+s*(b*f))-db*f := by ring

/-- Preserve a strict reserve under a relative price error. -/
theorem profile_pressure {q e z a : ℝ} (hq : 0 ≤ q)
    (he : e ≤ a/2) (hz : -e*q ≤ z) :
    a*q/2 ≤ a*q+z := by
  linarith [mul_le_mul_of_nonneg_right he hq]

/-- Joint absorption of price and mixed restart errors. -/
theorem profile_margin {x y k a e : ℝ} (he : 0 ≤ e)
    (hk : k+2*e ≤ a) (hc : 0 ≤ k) :
    k*(2*x*y)+e*(x^2+2*x*y) ≤ a*(x^2+y^2) := by
  linarith [mul_nonneg (add_nonneg hc he) (sq_nonneg (x-y)),
    mul_nonneg he (sq_nonneg y),
    mul_le_mul_of_nonneg_right hk (add_nonneg (sq_nonneg x) (sq_nonneg y))]


/-- Product rule for the feedback term in the price primitive. -/
theorem feedback_product (f df u du r dr s : ℝ) :
    (df*u+f*du-(dr+s))-(df*u-dr) = f*du-s := by ring

/-- Principal diffusion product in the lower split test. -/
theorem level_product (w z dz : ℝ) :
    (dz+z)*((1-w)*dz-(1+w)*z) =
    (1-w)*dz^2-2*w*z*dz-(1+w)*z^2 := by ring

/-- Shift of the exponential convolution after integration by parts. -/
theorem level_shift (p k u a : ℝ) :
    u-(p-1+k)*a+k*a = u+(1-p)*a := by ring

/-- Cancellation of the local term in the Euler commutator. -/
theorem noise_commutator (p h f a b c : ℝ) :
    -p*((h*f-p*b-c)-h*(f-p*a)) = -p*(p*h*a-p*b-c) := by ring

/-- The extra feedback cost can use an arbitrarily small reserve. -/
theorem feedback_margin {t : ℝ} (ht : 0 < t) (u v C : ℝ) :
    2*C*u*v ≤ t*v^2+(C*u)^2/t := by
  have h := cutoff_absorb ht (C*u) v
  linarith


/-- Local terms after moving the Euler transform through the divergence. -/
theorem variable_local (g dg a p z u : ℝ) :
    p*(dg*z+g*u)-a*p*z-p*g*(u+p*z)+p*((p-1)*g+a)*z =
      p*(dg-g)*z := by ring

/-- Potential after integration of the first derivative term. -/
theorem variable_drift (k p dg da : ℝ) :
    (p+k)*dg-(2*k*dg-da)/2 = p*dg+da/2 := by ring

/-- Cancellation at the critical exponent, with a variable inward ratio. -/
theorem variable_potential (k p g a : ℝ) (hc : 0 < p-1+k) :
    k*(k*g-a)-p*g+p*((p-1)*g+a)/(p-1+k) =
      -(a-k*g)*(k-p/(p-1+k)) := by
  field_simp
  <;> ring

/-- Extra contribution to the transformed mixed flux. -/
theorem variable_mixed (p h u z e : ℝ) :
    h*(u+p*z)-p*(h*z-e) = h*u+p*e := by ring

/-- Two-point bound for the past kernel in a decreasing weight. -/
theorem past_pair {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (u v : ℝ) : 2*a*c*u*v ≤ a*c*u^2+b*c*v^2 := by
  linarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg (u-v)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hc) (sq_nonneg v)]


/-- Pull back a pushforward law along a measurable left inverse.
This applies separately to state spaces and to trajectory spaces. -/
theorem law_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {g : Y → X} (hf : Measurable f) (hg : Measurable g)
    (hi : Function.LeftInverse g f) (μ ν : MeasureTheory.Measure X)
    (h : μ.map f = ν.map f) : μ = ν := by
  have he : g ∘ f = id := funext hi
  have hh := congrArg (fun m : MeasureTheory.Measure Y => m.map g) h
  change (μ.map f).map g = (ν.map f).map g at hh
  rw [MeasureTheory.Measure.map_map hg hf, MeasureTheory.Measure.map_map hg hf,
    he, MeasureTheory.Measure.map_id, MeasureTheory.Measure.map_id] at hh
  exact hh

/-- Time and price scaling cancels before any factor comparison. -/
theorem chart_scale {c : ℝ} (hc : 0 < c) (v m : ℝ) :
    c*v/(c*m) = v/m := by
  exact mul_div_mul_left v m hc.ne'

/-- The factor variance in the new coordinate. -/
theorem chart_variance {z : ℝ} (hz : 0 < z) (g j y : ℝ) :
    z*(g*j*(y*j/z)) = j^2*(y*g) := by
  field_simp
  <;> ring

/-- Normalized drift after the time-dependent change of variable. -/
theorem chart_drift {z j : ℝ} (hz : 0 < z) (hj : 0 < j)
    (g y a f t u h : ℝ) :
    j*(a-2*t*y+f)+y*g*h+2*u =
      j*(a+g*(y*h/j))+j*f+z*(2*(u/z)-2*t*(y*j/z)) := by
  field_simp
  <;> ring

/-- A strictly smaller inward ratio survives a uniform coordinate error. -/
theorem chart_inward {v e d r c : ℝ} (he : 0 < e) (hr : 0 < r)
    (hd : -c ≤ d) (hu : e ≤ 1+c) (hv : r*(1+c)+c < v) :
    r < (v+d)/e := by
  apply (lt_div_iff₀ he).2
  linarith [mul_le_mul_of_nonneg_left hu hr.le]


/-- The upper log integral on the interval of length two controls
the normalization of the weighted CDF. -/
theorem atom_normalizer {z u : ℝ} (hz : 0 ≤ z)
    (hu : 2*(1-u)^2 ≤ 1) (hm : z*u ≤ 9) : z ≤ 36 := by
  have h : 1/4 ≤ u := by
    by_contra! hlt
    linarith [sq_nonneg (u-1/4)]
  linarith [mul_le_mul_of_nonneg_left h hz]

/-- Recover a window estimate in the original probability. -/
theorem atom_window {z u a b : ℝ} (hz : 0 ≤ z) (hu : z ≤ 36)
    (ht : 16384*u^2 ≤ 1) (ha : a ≤ z*u) (hb : 16384*b ≤ z) :
    11/16 ≤ 1-a-b := by
  have h : u ≤ 1/128 := by
    linarith [sq_nonneg (u-1/128)]
  linarith [mul_le_mul_of_nonneg_left h hz]

/-- No measurable choice is needed to pass from the mixture to the sum. -/
theorem atom_mixture {t a b : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 11/16 ≤ t*a+(1-t)*b) :
    11/16 ≤ a+b := by
  linarith [mul_nonneg (sub_nonneg.mpr hu) ha, mul_nonneg ht hb]

/-- Quantitative loss in price mass, allowing a finite-time error. -/
theorem atom_price_loss {p a b e : ℝ} (hp : 11/16*p ≤ a+b)
    (ha : a ≤ 1/3+e) (hb : b ≤ 1/3+e) :
    p ≤ 32/33+(32/11)*e := by linarith

/-- Lyapunov computation for drift 3-y and variance y. -/
theorem atom_generator {y : ℝ} (hy : 0 < y) :
    (3-y)*(4*y^3-2/y^3)+y/2*(12*y^2+6/y^4) =
      18*y^3-4*y^4-3/y^3+2/y^2 := by
  field_simp
  <;> ring

/-- The drift plus dissipation is dominated by the potential. -/
theorem atom_lyapunov {y : ℝ} (hy : 0 < y) :
    (18*y^3-4*y^4-3/y^3+2/y^2)+(1+y^4+1/y^2+1/y^3) ≤
      21*(1+y^4+1/y^2) := by
  have h : y^3 ≤ 1+y^4 := by
    rcases le_total y 1 with h | h
    · have h3 : y^3 ≤ (1 : ℝ)^3 := by gcongr
      linarith [show 0 ≤ y^4 by positivity]
    · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ y^3 by positivity)]
  have he : 3/y^3 = 3*(1/y^3) := by ring
  have hf : 2/y^2 = 2*(1/y^2) := by ring
  rw [he, hf]
  linarith [show 0 ≤ y^4 by positivity, show 0 ≤ 1/y^2 by positivity,
    show 0 ≤ 1/y^3 by positivity]

end LSV.Calibration.Comparison.SplitPrice
