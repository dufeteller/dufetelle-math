/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Rigidity on a similarity ray

A lower supporting function suffices, even for a nondifferentiable norm.
-/

open Set MeasureTheory Filter

set_option autoImplicit false

namespace LSV.Calibration.Comparison.BlowUp

/-- Linear growth excludes a positive value when lower supports have
slope at least c x f(x) on the positive ray. -/
theorem ray_rigidity (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0))
    {c C : ℝ} (hc : 0 < c)
    (growth : ∀ x > 0, f x ≤ C + x)
    (support : ∀ x > 0, ∃ (g : ℝ → ℝ) (d : ℝ), g x = f x ∧
      (∀ y > 0, g y ≤ f y) ∧ HasDerivAt g d x ∧ c * x * f x ≤ d)
    (a : ℝ) (ha : 0 < a) : f a ≤ 0 := by
  by_contra! h
  obtain ⟨e, he, he'⟩ := exists_between (show (0 : ℝ) < min (f a / (2 * a ^ 2))
    (c * f a / 4) by positivity)
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he'
  have hu := (lt_div_iff₀ (by positivity : 0 < 2 * a ^ 2)).mp he₁
  obtain ⟨R, hR⟩ := exists_gt (max a (max C (2 / e)))
  obtain ⟨haR, hCR, heR⟩ := (show a < R ∧ C < R ∧ 2 / e < R by
    simpa only [max_lt_iff] using hR)
  have hsub : Icc a R ⊆ Ioi 0 := fun _ hy => ha.trans_le hy.1
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr haR.le)
    ((hf.mono hsub).sub (show ContinuousOn (fun t => e * t ^ 2) (Icc a R) by fun_prop))
  have hx0 : 0 < x := hsub hx
  have hh : f a - e * a ^ 2 ≤ f x - e * x ^ 2 := hm (left_mem_Icc.mpr haR.le)
  have hxR : x < R := by
    apply lt_of_le_of_ne hx.2
    rintro rfl
    nlinarith [growth x hx0, (div_lt_iff₀ he).mp heR,
      mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp heR) hx0]
  obtain ⟨g, d, heq, hle, hd, hd'⟩ := support x hx0
  have hm' : IsMaxOn (fun t => g t - e * t ^ 2) (Icc a R) x := by
    intro y hy
    change g y - e * y ^ 2 ≤ g x - e * x ^ 2
    rw [heq]
    exact (sub_le_sub (hle y (hsub hy)) (le_refl (e * y ^ 2))).trans (hm hy)
  have ht := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc a R).segment_subset hx (right_mem_Icc.mpr haR.le))
  have hl := hm'.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hd.sub (((hasDerivAt_id' x).pow 2).const_mul e)).hasFDerivAt.hasFDerivWithinAt ht
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hl
  have hw : f a < 2 * f x := by nlinarith [mul_nonneg he.le (sq_nonneg x)]
  have hw' : 2 * e < c * f x := by nlinarith
  exact (not_lt_of_ge hl) (mul_pos (sub_pos.mpr hxR) (by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    nlinarith [mul_lt_mul_of_pos_right hw' hx0]))

/-- Inverse normalization on a zero-mass tangent k. The scalar b is the
mean of a norming test under the normalized probability. -/
theorem inverse_pairing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k w : Ω → ℝ} {b l : ℝ} (hb : |b| ≤ 1) (hw : ∀ᵐ y ∂μ, l ≤ w y)
    (hk : Integrable k μ) (hz : ∫ y, k y ∂μ = 0)
    (hi : Integrable (fun y => w y * (|k y| - b * k y)) μ) :
    l * (∫ y, |k y| ∂μ) ≤ ∫ y, w y * (|k y| - b * k y) ∂μ := by
  have h := integral_mono_ae ((hk.abs.sub (hk.const_mul b)).const_mul l) hi (by
    filter_upwards [hw] with y hy
    have hu : b * k y ≤ |k y| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (one_mul _).le
    exact mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hu))
  simpa only [Pi.sub_apply, integral_const_mul, integral_sub hk.abs (hk.const_mul b), hz,
    mul_zero, sub_zero] using h

/-- Vanishing of a similarity tangent from the scalar tested ODE.
The measure may depend on the contact point. -/
theorem tangent_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) {l C : ℝ} (hl : 0 < l)
    (growth : ∀ x > 0, f x ≤ C + x)
    (tested : ∀ x > 0, ∃ (μ : Measure Ω) (k w : Ω → ℝ) (b : ℝ) (g : ℝ → ℝ),
      |b| ≤ 1 ∧ (∀ᵐ y ∂μ, l ≤ w y) ∧ Integrable k μ ∧ (∫ y, k y ∂μ) = 0 ∧
      Integrable (fun y => w y * (|k y| - b * k y)) μ ∧
      f x = (∫ y, |k y| ∂μ) ∧ g x = f x ∧ (∀ y > 0, g y ≤ f y) ∧
      HasDerivAt g (x / 2 * ∫ y, w y * (|k y| - b * k y) ∂μ) x)
    (a : ℝ) (ha : 0 < a) : f a = 0 := by
  apply le_antisymm
  · refine ray_rigidity f hf (half_pos hl) growth ?_ a ha
    intro x hx
    obtain ⟨μ, k, w, b, g, hb, hw, hk, hz, hi, he, hg, hu, hd⟩ := tested x hx
    refine ⟨g, _, hg, hu, hd, ?_⟩
    rw [he]
    convert mul_le_mul_of_nonneg_left (inverse_pairing hb hw hk hz hi)
      (half_pos hx).le using 1
    ring
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := tested a ha
    rw [he]
    exact integral_nonneg (fun _ => abs_nonneg _)

/-- Weighted entropy comparison after division by the mean. -/
theorem entropy_ratio {a b m f g : ℝ} (ha : 0 < a) (hm : a ≤ m)
    (hb : m ≤ b) (hg : 0 ≤ g) (hl : a*f ≤ m*g) (hu : m*g ≤ b*f) :
    a/b*f ≤ g ∧ g ≤ b/a*f := by
  have hp := lt_of_lt_of_le (lt_of_lt_of_le ha hm) hb
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hp, le_div_iff₀ ha]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hb hg]
  · linarith [mul_le_mul_of_nonneg_right hm hg]

/-- The entropy flux uses a derivative of the weighted numerator
and a compensating derivative of the normalizer. -/
theorem entropy_flux (A m r dm dA : ℝ) :
    ((dA-dm)*m-(A-m+r)*dm)+(r-m)*dm = dA*m-A*dm-m*dm := by ring

/-- Scalar cancellation for the regularized entropy dissipation. -/
theorem entropy_young {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    -(y^2)/(4*a) ≤ a*x^2-y*x := by
  have hp : 0 < 4*a := by positivity
  apply (div_le_iff₀ hp).2
  linarith [sq_nonneg (2*a*x-y)]

/-- Sign of the Gaussian supersolution residual after multiplication
by the positive denominator 4 u² r². -/
theorem gaussian_reserve {l c u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hl : l ≤ c) (hc : c ≤ u) (x : ℝ) :
    0 ≤ -2*l*u*r+u*x^2-c*(x^2-2*u*r) := by
  linarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hl) (mul_pos hu hr).le]

/-- Secant with the reference tilt held fixed. -/
theorem frozen_secant {m n f g u v j k r : ℝ}
    (hu : m*u = r*f-j) (hv : n*v = r*g-k) :
    m*(u-v) = r*(f-g)-(j-k)+(n-m)*v := by
  linarith

/-- Linearization error from the scalar denominator alone. -/
theorem frozen_residual {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (z : ℝ) :
    z/m-z/n = (n-m)*z/(m*n) := by
  field_simp

/-- Real quadratic pairing from the Lyapunov identity. -/
theorem frozen_pair {m b x : ℝ} (hm : 0 < m) (h : m*b+b*m = x) :
    b = x/(2*m) := by
  apply (eq_div_iff (by positivity : 2*m ≠ 0)).2
  linarith

/-- Budget for one improvement step, after fixing the cylinder radius
and smoothing radius in that order. -/
theorem frozen_improvement {e f a b c : ℝ} (he : 0 ≤ e)
    (hf : f ≤ e*(a+b+c)) (ha : a ≤ 1/8) (hb : b ≤ 1/8)
    (hc : c ≤ 1/4) : f ≤ e/2 := by
  have h : a+b+c ≤ 1/2 := by linarith
  linarith [mul_le_mul_of_nonneg_left h he]

/-- Restricting after arbitrarily many improvements forces zero excess. -/
theorem frozen_flat {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ eps : ℝ, 0 < eps → x ≤ eps) : x = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hx (Ne.symm hn)
  linarith [h (x/2) (half_pos hp)]

/-- The nonnegative defect of the squared norm vanishes by testing
against arbitrarily close constant reference sections. -/
theorem cdf_defect {d n C : ℝ} (hd : n ≤ d) (hc : 0 ≤ C)
    (ht : ∀ r : ℝ, 0 < r → ∃ z : ℝ, 0 ≤ z ∧ d-n+z ≤ C*r) :
    d = n := by
  have hh : d-n = 0 := by
    apply frozen_flat (sub_nonneg.mpr hd)
    intro e he
    have hp : 0 < C+1 := by linarith
    obtain ⟨z, hz, h⟩ := ht (e/(C+1)) (div_pos he hp)
    have hq : (C+1)*(e/(C+1)) = e := by field_simp
    linarith [div_pos he hp]
  linarith

/-- With the same denominator the tilt commutes with averaging. -/
theorem common_mean_tilt (v m a b t : ℝ) :
    v*(t*a+(1-t)*b)/m = t*(v*a/m)+(1-t)*(v*b/m) := by
  simp only [div_eq_mul_inv]
  ring

/-- Endpoint loss when translating a logarithmic average. -/
theorem shift_average {T h a b : ℝ} (ht : 0 < T)
    (ha : |a| ≤ h) (hb : |b| ≤ h) :
    |(a-b)/T| ≤ 2*h/T := by
  rw [abs_div, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

/-- Recover mean-square convergence from the three scalar pairings. -/
theorem cdf_square_error {x y z e : ℝ} (hx : x ≤ z+e)
    (hy : z-e ≤ y) : x-2*y+z ≤ 3*e := by linarith

/-- Tangent remainder for the inverse-level observable. -/
theorem inverse_level_remainder {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    (x-m)^2/(m^2*x) = (1/x-1/m) + (1/m^2)*(x-m) := by
  field_simp
  ring

/-- Exact defect for a probability average on a logarithmic window. -/
theorem inverse_level_average {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {m : ℝ}
    (hf : Integrable f μ) (hr : Integrable (fun x => 1 / f x) μ)
    (hp : ∀ x, 0 < f x) (hm : 0 < m) (hmean : (∫ x, f x ∂μ) = m) :
    (∫ x, (f x-m)^2/(m^2*f x) ∂μ) = (∫ x, 1 / f x ∂μ) - 1/m := by
  have he : (fun x => (f x-m)^2/(m^2*f x)) =
      (fun x => (1/f x-1/m) + (1/m^2)*(f x-m)) :=
    funext fun x => inverse_level_remainder (hp x) hm
  have h₁ : Integrable (fun x => 1/f x-1/m) μ := hr.sub (integrable_const (1/m))
  have h₂ : Integrable (fun x => (1/m^2)*(f x-m)) μ :=
    (hf.sub (integrable_const m)).const_mul (1/m^2)
  rw [he, integral_add h₁ h₂,
    integral_sub hr (integrable_const (1/m)), integral_const_mul,
    integral_sub hf (integrable_const m), hmean]
  simp

/-- Nonnegative remainder yields the supporting line for weak limits. -/
theorem inverse_level_support {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    1/m - (1/m^2)*(x-m) ≤ 1/x := by
  have h : 0 ≤ (x-m)^2/(m^2*x) := by positivity
  rw [inverse_level_remainder hx hm] at h
  linarith

/-- Variance is bounded by the inverse defect times the upper cube. -/
theorem inverse_level_cube {x m b : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hu : x ≤ b) (hv : m ≤ b) :
    (x-m)^2 ≤ b^3*((x-m)^2/(m^2*x)) := by
  have hd : 0 < m^2*x := by positivity
  have h : m^2*x ≤ b^3 := by
    rw [pow_succ b 2]
    gcongr
  rw [← mul_div_assoc, le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (x-m))]

/-- The diagonal covariance removes the denominator of each cell.
Here x is the weighted second moment and y the mean tilted mass. -/
theorem cell_covariance {x y z v m : ℝ} (hv : 0 < v) (hm : 0 < m)
    (hl : v*x ≤ z) (hc : z = m*y) : x/m ≤ y/v := by
  apply (div_le_div_iff₀ hm hv).2
  linarith

/-- Summing the diagonal bounds over a finite level partition. -/
theorem partition_covariance {ι : Type*} (s : Finset ι)
    (x y z v m : ι → ℝ) (hv : ∀ i ∈ s, 0 < v i)
    (hm : ∀ i ∈ s, 0 < m i) (hl : ∀ i ∈ s, v i*x i ≤ z i)
    (hc : ∀ i ∈ s, z i = m i*y i) :
    (∑ i ∈ s, x i/m i) ≤ ∑ i ∈ s, y i/v i := by
  exact Finset.sum_le_sum fun i hi =>
    cell_covariance (hv i hi) (hm i hi) (hl i hi) (hc i hi)

/-- Subtracting the unit mass converts the raw square to a
nonnegative sum of squared deviations. -/
theorem partition_square {ι : Type*} (s : Finset ι) (p m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) (hp : (∑ i ∈ s, p i) = 1)
    (hn : (∑ i ∈ s, m i) = 1) :
    (∑ i ∈ s, (p i-m i)^2/m i) = (∑ i ∈ s, (p i)^2/m i) - 1 := by
  calc
    _ = ∑ i ∈ s, ((p i)^2/m i - 2*p i + m i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hm i hi
      field_simp
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hn]
      ring

/-- Arbitrarily fine partitions force the variance of a fixed test
event to vanish. -/
theorem cell_variance_zero {x C : ℝ} (hx : 0 ≤ x) (hc : 0 < C)
    (h : ∀ e : ℝ, 0 < e → x ≤ C*e) : x = 0 := by
  apply frozen_flat hx
  intro e he
  have hu := h (e/C) (div_pos he hc)
  have heq : C*(e/C) = e := by field_simp
  exact hu.trans_eq heq

/-- Weighted square detecting collapse in a tilted price-density limit. -/
theorem wing_square {v : ℝ} (hv : 0 < v) (m : ℝ) :
    (v-m)^2/v = (v-2*m)+m^2*(1/v) := by
  field_simp
  ring

/-- Equality in the inverse moment inequality forces the multiplier
to be constant under the conditional law. -/
theorem wing_collapse {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → ℝ} {m : ℝ}
    (hv : ∀ x, 0 < v x) (hi : Integrable v μ)
    (hj : Integrable (fun x => 1 / v x) μ)
    (hm : (∫ x, v x ∂μ) = m)
    (he : m*(∫ x, 1 / v x ∂μ) = 1) :
    ∀ᵐ x ∂μ, v x = m := by
  have hf : (fun x => (v x-m)^2/v x) =
      (fun x => (v x-2*m)+m^2*(1/v x)) :=
    funext fun x => wing_square (hv x) m
  have h₁ : Integrable (fun x => v x-2*m) μ := hi.sub (integrable_const (2*m))
  have h₂ := hj.const_mul (m^2)
  have hg : Integrable (fun x => (v x-m)^2/v x) μ := by
    rw [hf]
    exact h₁.add h₂
  have hz : (∫ x, (v x-m)^2/v x ∂μ) = 0 := by
    rw [hf, integral_add h₁ h₂, integral_const_mul, integral_sub hi (integrable_const (2*m)),
      hm]
    have hc : (∫ _ : Ω, 2*m ∂μ) = 2*m := by simp
    rw [hc]
    have he' : m*(m*(∫ x, 1 / v x ∂μ)) = m*1 := congrArg (fun z : ℝ => m*z) he
    linarith
  have hn : 0 ≤ᵐ[μ] (fun x => (v x-m)^2/v x) :=
    Filter.Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hv x).le
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp hz
  filter_upwards [ha] with x hx
  change (v x-m)^2/v x = 0 at hx
  have hs : (v x-m)^2 = 0 := (div_eq_zero_iff.mp hx).resolve_right (hv x).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

/-- Spatial Lamperti normalization for the initial target. -/
theorem wing_normalize {s : ℝ} (hs : 0 < s) (d : ℝ) :
    s^2*(-1/s-d/s^2) = -(s+d) := by
  field_simp
  ring

/-- Separate the exceptional-event contribution before dividing
by the rare-event tail. -/
theorem wing_interval_lower {c d t p q e y : ℝ} (ht : 0 < t)
    (hc : 0 < c) (hl : d*p ≤ y) (hu : y ≤ c*t*q+e) :
    (d*p-e)/(c*t) ≤ q := by
  apply (div_le_iff₀ (mul_pos hc ht)).2
  linarith

/-- Upper integrated density bound for the other side of the comparison. -/
theorem wing_interval_upper {c d t p q e y : ℝ} (ht : 0 < t)
    (hc : 0 < c) (hl : c*t*q-e ≤ y) (hu : y ≤ d*p) :
    q ≤ (d*p+e)/(c*t) := by
  apply (le_div_iff₀ (mul_pos hc ht)).2
  linarith

/-- The Gaussian strip cost dominates the exponential tail ratio. -/
theorem wing_strip {a b j : ℝ} (ha : 0 < a) :
    b*j-a*j^2 ≤ b^2/(2*a)-a*j^2/2 := by
  have h : b*j-a*j^2+a*j^2/2 ≤ b^2/(2*a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*a)).2
    linarith [sq_nonneg (a*j-b)]
  linarith

/-- The natural time scale is negligible compared with elapsed time
precisely when the squared distance dominates elapsed time. -/
theorem wing_time_ratio {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    (t/d)^2/t = t/d^2 := by
  field_simp

/-- Vanishing of an affine defect at two far points with fixed
separation forces the slope to vanish. -/
theorem wing_affine_slope {a b : ℝ}
    (h : ∀ e : ℝ, 0 < e → ∃ x : ℝ, |a*x+b| ≤ e ∧ |a*(x+1)+b| ≤ e) :
    a = 0 := by
  have hz : |a| = 0 := by
    apply frozen_flat (abs_nonneg a)
    intro e he
    obtain ⟨x, hx, hy⟩ := h (e/2) (half_pos he)
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  exact abs_eq_zero.mp hz

/-- The inverse moment defect controls the multiplier dispersion,
even when the level set contains several factor values. -/
theorem level_dispersion {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → ℝ} {m : ℝ}
    (hv : ∀ x, 0 < v x) (hi : Integrable v μ)
    (hj : Integrable (fun x => 1 / v x) μ)
    (hm : (∫ x, v x ∂μ) = m) :
    (∫ x, (v x-m)^2/v x ∂μ) = m*(m*(∫ x, 1 / v x ∂μ)-1) := by
  have hf : (fun x => (v x-m)^2/v x) =
      (fun x => (v x-2*m)+m^2*(1/v x)) :=
    funext fun x => wing_square (hv x) m
  have h₁ : Integrable (fun x => v x-2*m) μ := hi.sub (integrable_const (2*m))
  have h₂ := hj.const_mul (m^2)
  rw [hf, integral_add h₁ h₂, integral_const_mul, integral_sub hi (integrable_const (2*m)),
    hm]
  have hc : (∫ _ : Ω, 2*m ∂μ) = 2*m := by simp
  rw [hc]
  ring

/-- Dual estimate for the mean term against the level weight. -/
theorem level_dual (r u d : ℝ) :
    (u-r*d)^2 ≤ (u^2+r^2)*(1+d^2) := by
  linarith [sq_nonneg (u*d+r)]

/-- A translated profile with increment b preserves the weight
up to a quadratic loss in the rescaled shift. -/
theorem level_shift_bound {r u b t : ℝ} (hb : b^2 ≤ r^2*t^2) :
    r^2+(u+b)^2 ≤ 2*(1+t^2)*(r^2+u^2) := by
  linarith [sq_nonneg (u-b), sq_nonneg r, sq_nonneg (t*u)]

/-- Combine two estimates on the overlap with a common mixed flux. -/
theorem level_blend {s a b c d : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (ha : a ≤ b) (hc : c ≤ d) :
    (1-s)*a+s*c ≤ (1-s)*b+s*d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hc hs)

/-- The two center laws, written relative to the common factor law,
give the opposite sign to the Laplace pairing. -/
theorem center_sign {v a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    v*(a-b)*(1/a-1/b) = -(v*(a-b)^2/(a*b)) := by
  field_simp
  ring

/-- Rigidity once the nonnegative Laplace pairing has been transferred
to its expression in the two center normalizers. -/
theorem center_rigidity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v a b : Ω → ℝ}
    (hv : ∀ x, 0 < v x) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (hi : Integrable (fun x => v x*(a x-b x)^2/(a x*b x)) μ)
    (hs : 0 ≤ ∫ x, v x*(a x-b x)*(1/a x-1/b x) ∂μ) :
    ∀ᵐ x ∂μ, a x = b x := by
  have he : (fun x => v x*(a x-b x)*(1/a x-1/b x)) =
      (fun x => -(v x*(a x-b x)^2/(a x*b x))) :=
    funext fun x => center_sign (ha x) (hb x)
  rw [he, integral_neg] at hs
  have hn : 0 ≤ᵐ[μ] (fun x => v x*(a x-b x)^2/(a x*b x)) :=
    Filter.Eventually.of_forall fun x =>
      div_nonneg (mul_nonneg (hv x).le (sq_nonneg _)) (mul_pos (ha x) (hb x)).le
  have hz : (∫ x, v x*(a x-b x)^2/(a x*b x) ∂μ) = 0 :=
    le_antisymm (by linarith) (integral_nonneg_of_ae hn)
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  filter_upwards [heq] with x hx
  change v x*(a x-b x)^2/(a x*b x) = 0 at hx
  have hp := (div_eq_zero_iff.mp hx).resolve_right (mul_pos (ha x) (hb x)).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left (hv x).ne'))

/-- Bound on the square root of the inverse center moment. -/
theorem center_moment {r m : ℝ} (hr : 0 < r) (h : r^2 ≤ r*m) :
    r ≤ m := by
  apply le_of_mul_le_mul_left _ hr
  linarith

/-- Spatial cutoff estimate for the scalar cumulative equation. -/
theorem center_cutoff {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    4*a*u*v ≤ a*u^2+4*a*v^2 := by
  linarith [mul_nonneg ha (sq_nonneg (u-2*v))]

/-- The extra drift term is independent of the level after testing
with the variance-weighted logarithm. -/
theorem forward_entropy_point {v h j : ℝ} (hv : 0 < v) (c : ℝ) :
    v*j*(j/h+c/v) = v*j^2/h+c*j := by
  rw [mul_add]
  have hc : v*j*(c/v) = c*j := by
    field_simp

  rw [hc]
  ring

/-- Calibration annihilates the signed drift after factor integration. -/
theorem forward_entropy_cancel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v h j : Ω → ℝ} (hv : ∀ x, 0 < v x)
    (hj : Integrable j μ) (hc : (∫ x, j x ∂μ) = 0)
    (hd : Integrable (fun x => v x*j x^2/h x) μ) (c : ℝ) :
    (∫ x, v x*j x*(j x/h x+c/v x) ∂μ) =
      ∫ x, v x*j x^2/h x ∂μ := by
  have he : (fun x => v x*j x*(j x/h x+c/v x)) =
      (fun x => v x*j x^2/h x+c*j x) :=
    funext fun x => forward_entropy_point (hv x) c
  rw [he, integral_add hd (hj.const_mul c), integral_const_mul, hc, mul_zero, add_zero]

/-- Algebra of the perspective derivative of the regularized entropy. -/
theorem forward_perspective (dS dA A B r e : ℝ) :
    dS*(A+e*B)+dA-dS*A+r-r = dA+e*dS*B := by ring

/-- Normalizing the integrating factor using the fixed factor marginal. -/
theorem forward_normalize {a b c : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    a*|c-1/b| ≤ |c*b-1| := by
  have hp := lt_of_lt_of_le ha hb
  calc
    _ ≤ b*|c-1/b| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = |c*b-1| := by
      have he : b*(c-1/b) = c*b-1 := by
        field_simp

      rw [← he, abs_mul, abs_of_pos hp]

/-- Weighted product of true and reconstructed currents. -/
theorem current_reserve {w : ℝ} (hw : 0 ≤ w) (j r : ℝ) :
    w*j^2/2-w*r^2/2 ≤ w*j*(j-r) := by
  linarith [mul_nonneg hw (sq_nonneg (j-r))]

/-- Dual test proving lower semicontinuity of the action. -/
theorem current_dual {h : ℝ} (hh : 0 < h) (j u : ℝ) :
    2*j*u-h*u^2 ≤ j^2/h := by
  apply (le_div_iff₀ hh).2
  linarith [sq_nonneg (j-h*u)]

/-- The optimal dual input recovers the action. -/
theorem current_dual_eq {h : ℝ} (hh : 0 < h) (j : ℝ) :
    2*j*(j/h)-h*(j/h)^2 = j^2/h := by
  field_simp
  ring

/-- Scalar commutator on a finite partition, including the derivative
of the normalization term. -/
theorem scalar_commutator {ι : Type*} (s : Finset ι) (k b p : ι → ℝ)
    (m d u : ℝ) :
    (∑ i ∈ s, k i*(b i*p i)) - (m*(∑ i ∈ s, k i*p i)+d*u) =
    (∑ i ∈ s, k i*(b i-m)*p i)-d*u := by
  rw [sub_add_eq_sub_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Removing the conditional center in the integrated mixed term
uses only the zero mass of the factor derivative. -/
theorem score_center {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s j : Ω → ℝ} (m : ℝ)
    (hi : Integrable (fun x => s x*j x) μ) (hj : Integrable j μ)
    (hz : (∫ x, j x ∂μ) = 0) :
    (∫ x, (s x-m)*j x ∂μ) = ∫ x, s x*j x ∂μ := by
  have he : (fun x => (s x-m)*j x) = (fun x => s x*j x-m*j x) :=
    funext fun x => sub_mul (s x) m (j x)
  rw [he, integral_sub hi (hj.const_mul m), integral_const_mul, hz, mul_zero, sub_zero]

/-- Recover the size of the centering term from the scalar score. -/
theorem score_mean {q m Q u : ℝ} (hq : 0 < q)
    (hm : q*m = q*Q-u) :
    q*m^2 ≤ 2*q*Q^2+2*u^2/q := by
  have hu : u = q*(Q-m) := by linarith
  rw [hu]
  have h : 2*(q*(Q-m))^2/q = 2*q*(Q-m)^2 := by
    field_simp

  rw [h]
  linarith [mul_nonneg hq.le (sq_nonneg (m-2*Q))]

/-- Strict correlation leaves a positive centered quadratic form. -/
theorem score_gap {k c : ℝ} (hp : -k ≤ c) (hu : c ≤ k) (x y : ℝ) :
    (1-k)*(x^2+y^2) ≤ x^2+2*c*x*y+y^2 := by
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (x+y))]

/-- In a parabolic price box the scalar gradient integral gains one
power of the spatial radius. -/
theorem score_scaling {r : ℝ} (hr : 0 < r) (g : ℝ) :
    r^2*r*(g/r)^2 = r*g^2 := by
  field_simp

/-- The factor generator's two mixed derivatives cancel after tilting.
Here g and j are the first and second derivatives of the log ratio. -/
theorem tilted_factor_generator (v w u d b f l m g j : ℝ) :
    f * (d * (u*l + 2*w*g + v*j) + 2*b*(w*l + v*g)) -
      (d * (u*(f-m) + 2*w*(f*g) + v*(f*(j+g^2))) +
        2*b*(w*(f-m) + v*(f*g))) =
    (d*u + 2*b*w)*(f*l-f+m) - d*v*f*g^2 := by
  ring

/-- Integrated price production. H is the integral of hD, R that
of hs, and the zero mass of the residual current gives aH = -R. -/
theorem tilted_price_production {a H R : ℝ} (ha : 0 < a)
    (hc : a*H = -R) (Q W b e L Z : ℝ) :
    -a*Q - b*e*H + e*W + b*e^2/a*R + L*Z =
      -a*Q + b*e/a*R + e*W + b*e^2/a*R + L*Z := by
  have hr : R = -(a*H) := by linarith
  rw [hr]
  field_simp
  ring

/-- Absorb the mixed current error while retaining half the dissipation. -/
theorem tilted_price_absorb {c : ℝ} (hc : 0 < c) (X B S K : ℝ) :
    -c*X^2 + K*B*S*X ≤ -(c/2)*X^2 + K^2*B^2*S^2/(2*c) := by
  field_simp
  nlinarith [sq_nonneg (c*X-K*B*S)]

/-- Moving Gaussian proxy. The term b*m-a*g*N is common to all labels. -/
theorem proxy_price_split (v j b m a g N ratio a₀ : ℝ) :
    v*j + b*m - v*b - a*g*N*ratio + a*v*g =
      v*j + (b*m-a*g*N) + v*((a-a₀)*g-(b-a₀*g)) +
        a*g*N*(1-ratio) := by
  ring

/-- After integrating the Gaussian second derivative and moving the
derivative off the density in the term with the weight derivative. -/
theorem proxy_factor_split (v w d D B u L R e : ℝ) :
    -v*L*(d*(L+u)+B) + R*e + d*w*L - B*w*e + D*(w+v*L)*u =
      -d*v*L^2 + v*L*((D-d)*u-B) + d*w*L + (R-B*w)*e + D*w*u := by
  ring

/-- Price entropy production controls the squared velocity mismatch. -/
theorem proxy_velocity_bound (a U R : ℝ) :
    (a*U+R)^2 ≤ 2*a*(U*(a*U+R)) + R^2 := by
  linarith [sq_nonneg (a*U)]

/-- Variation of R*(u-1)^2 when the reference log derivative is
s and the log likelihood derivative is l. -/
theorem cell_hellinger_variation (R u s l : ℝ) :
    R*s*(u-1)^2 + R*2*(u-1)*(u*l/2) =
      R*(u-1)*u*l + R*(u-1)^2*s := by
  ring

/-- Absorb the mixed term in the integrated price cell estimate.
The variables m and d stand for square roots of cell integrals. -/
theorem cell_current_young {e : ℝ} (he : 0 < e) (w m d : ℝ) :
    w*m*d ≤ e*d^2 + w^2*m^2/(4*e) := by
  field_simp
  linarith [sq_nonneg (2*e*d-w*m)]

/-- Scaling of a time pulse in the square of the cell mass. -/
theorem cell_pulse_cost {r : ℝ} (hr : 0 < r) :
    r^6 * (r / r^5)^2 = 1/r^2 := by
  field_simp

/-- Mixed flux with the same covariance coefficient in both terms.
Here m is the conditional-mean ratio and p = r*f. -/
theorem mixed_common_flux (r f m v w x y j u : ℝ) :
    r*f*(v*j+w*x) -
      r*(v*(f*j+f*(x+u)*y)+w*(f*(x+u)-m*u)) =
      -(v*(r*f)*y*(x+u)+w*(r*f-m*r)*u) := by
  ring

/-- The derivative of the inverse square root in the mismatch
restores half of the two normalization terms. -/
theorem mixed_half_restore (c p v w B x y u g : ℝ) :
    -c*(v*p*y*(x+u)+w*B*u)+(g+c*u/2)*(v*p*y+w*B) =
      -c*v*p*y*(x+u/2)-c*w*B*u/2+g*(v*p*y+w*B) := by
  ring

/-- The unweighted second moment after subtracting half the mean. -/
theorem mixed_half_mean (second mean : ℝ) :
    second - 2*(mean/2)*mean + (mean/2)^2 =
      second - 3*mean^2/4 := by
  ring

/-- Remaining dissipation after bounding the principal mixed term. -/
theorem mixed_current_gap {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    (1-k)*(x^2+y^2) ≤ x^2+y^2-2*k*x*y := by
  linarith [mul_nonneg hk (sq_nonneg (x-y))]

/-- Fourier energy in real coordinates. x,y are the components of
the scaled price derivative and u,v those of the primitive. -/
theorem trace_fourier_square (x y u v c d f : ℝ) :
    x^2+y^2+2*f*c*(y*u-x*v)+f^2*d*(u^2+v^2) =
      (x-f*c*v)^2+(y+f*c*u)^2+f^2*(d-c^2)*(u^2+v^2) := by
  ring

theorem trace_fourier_nonneg {c d : ℝ} (hc : c^2 ≤ d) (x y u v f : ℝ) :
    0 ≤ x^2+y^2+2*f*c*(y*u-x*v)+f^2*d*(u^2+v^2) := by
  rw [trace_fourier_square]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Testing the limiting covariance against all scalar directions. -/
theorem trace_covariance_limit {c d : ℝ}
    (h : ∀ b : ℝ, 0 ≤ d-2*b*c+b^2) : c^2 ≤ d := by
  linarith [h c]

/-- The normalized price score and its centered multiplier correction
are orthogonal directions. Use their variance bound before absorption. -/
theorem orthogonal_price_bound {theta u b Q : ℝ} (ht : 0 < theta)
    (hb : b^2 ≤ theta^2*(Q-u^2)) :
    2*u*b ≤ theta*Q := by
  apply le_of_mul_le_mul_left _ ht
  linarith [sq_nonneg (theta*u-b)]

/-- Square completion in the factor score keeps the full price
coercivity margin 1-c^2. -/
theorem orthogonal_factor_square (x y c : ℝ) :
    x^2+2*c*x*y+y^2 = (y+c*x)^2+(1-c^2)*x^2 := by
  ring

/-- After removal of the conditional mean derivative the only
unabsorbed cost is quadratic in the weighted reference score. -/
theorem orthogonal_flux_cost {gap : ℝ} (hg : 0 < gap) (x K H : ℝ) :
    -gap*x^2+K*H*x ≤ K^2*H^2/(4*gap) := by
  field_simp
  linarith [sq_nonneg (2*gap*x-K*H)]

theorem orthogonal_mean_derivative {m : ℝ} (hm : 0 < m) (n u w : ℝ) :
    n*u/m^2-w/m = n*(u-w)/m^2-(1-n/m)*w/m := by
  field_simp
  ring

/-- Both integrations by parts have the same integrated value. -/
theorem signed_mixed_integral {x y t : ℝ} (hx : x = t) (hy : y = t) :
    4*x-2*y = 2*t := by
  linarith

/-- Here s is the positive square root of n/m. The derivative
remainder e is kept explicit for the conditional estimate. -/
theorem signed_mixed_coefficient {s g b e : ℝ} (hs : 0 < s)
    (hg : 2*s*g = s^2*b+e) (c : ℝ) :
    4*c*g = 2*(s*c)*b+2*c*e/s := by
  have he : e = 2*s*g-s^2*b := by linarith
  rw [he]
  field_simp
  ring

/-- Both quadratic terms now involve exactly the same price score. -/
theorem signed_mixed_center (a c d u z b : ℝ) :
    -a*u^2-2*c*u*z-d*z^2+a*b*u+2*c*b*z =
      -(a*(u-b)^2+2*c*(u-b)*z+d*z^2)-b*(a*(u-b)) := by
  ring

/-- Taking the conditional expectation of the adjusted price score. -/
theorem signed_marginal_center {m : ℝ} (hm : 0 < m)
    (a vu u b : ℝ) (hb : m*b = vu-m*u) :
    a/m*(vu-b*m) = a*u := by
  have hv : vu = m*b+m*u := by linarith
  rw [hv]
  field_simp
  ring

/-- Retain half of the strict correlation gap. -/
theorem signed_mixed_absorb {k : ℝ} (hk : k < 1) (D r : ℝ) :
    -(1-k)*D^2+r*D ≤ -((1-k)/2)*D^2+r^2/(2*(1-k)) := by
  have hp : 0 < 1-k := sub_pos.mpr hk
  field_simp
  linarith [sq_nonneg ((1-k)*D-r)]

/-- Conditional transfer from a quadratic bound on a centered log mgf.
The entropy is represented as the square of r. -/
theorem reference_transfer {r c K d : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : c*r*d ≤ r^2+K*(c*r)^2) :
    d ≤ (1+K*c^2)*r/c := by
  apply (le_div_iff₀ hc).2
  apply le_of_mul_le_mul_left _ hr
  linarith

/-- Large conditional entropy regime for the centered product. -/
theorem reference_product_large {F J : ℝ} (h : 1 ≤ F) (hj : 0 ≤ J) :
    (1+F)*(J+F) ≤ 2*F*(J+F) := by
  have hf : 0 ≤ F := by linarith
  exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hj hf)

/-- Tangent estimate for exponential averaging under the entropy weight. -/
theorem reference_exp_tangent (u b : ℝ) :
    u ≤ b - 1 + Real.exp (u-b) := by
  linarith [Real.add_one_le_exp (u-b)]

/-- Integrated exponential averaging with a chosen logarithmic cutoff. -/
theorem reference_exp_average {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (b : ℝ) (hf : Integrable f μ)
    (hb : Integrable (fun _ : α => b - 1) μ)
    (he : Integrable (fun x => Real.exp (f x-b)) μ) :
    (∫ x, f x ∂μ) ≤ (∫ _x : α, b - 1 ∂μ) +
      ∫ x, Real.exp (f x-b) ∂μ := by
  rw [← integral_add hb he]
  exact integral_mono hf (hb.add he) (fun x => reference_exp_tangent (f x) b)

/-- On the large gradient set the shifted logarithm absorbs the
loss from the density weight. Here v is the squared transformed
logarithm and z the scaled squared gradient. -/
theorem score_log_shift {v z : ℝ} (hv : 1 ≤ v) (hz : 1 ≤ 2*z) :
    2*z ≤ 1-v+4*v*z := by
  linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hz)]

theorem score_large_gradient {v z : ℝ} (hv : 1 ≤ v) (hz : 1 ≤ 2*z) :
    z^2 ≤ Real.exp (1-v+4*v*z) := by
  have hp : 0 ≤ z := by linarith
  have he : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  calc
    z^2 ≤ Real.exp z * Real.exp z := by
      rw [sq]
      exact mul_self_le_mul_self hp he
    _ = Real.exp (2*z) := by rw [two_mul, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (score_log_shift hv hz)

/-- Squared growth after chaining the local oscillation estimate. -/
theorem score_anchor_growth {u a d h : ℝ} (hu : 0 ≤ u)
    (hc : u ≤ a+d) (ha : a^2 ≤ h) :
    u^2 ≤ 2*h+2*d^2 := by
  have hs := mul_self_le_mul_self hu hc
  linarith [sq_nonneg (a-d)]

/-- Return from a bound on the negative logarithm to the density. -/
theorem score_density_lower {g b : ℝ} (hg : 0 < g)
    (hb : -Real.log g ≤ b) : Real.exp (-b) ≤ g := by
  calc
    Real.exp (-b) ≤ Real.exp (Real.log g) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = g := Real.exp_log hg

/-- Outside the price-dependent interval the squared excess pays
the entire price penalty in the conditional tail estimate. -/
theorem conditional_tail_excess {d l : ℝ} (hl : 0 ≤ l) (hd : l ≤ d) :
    (d-l)^2 ≤ d^2-l^2 := by
  linarith [mul_nonneg hl (sub_nonneg.mpr hd)]

theorem conditional_tail_slope {b L C : ℝ} (hb : 0 ≤ b)
    (hs : C ≤ b*L^2) {d z : ℝ} (hl : 0 ≤ L*z) (hd : L*z ≤ d) :
    Real.exp (b*(d-L*z)^2+C*z^2) ≤ Real.exp (b*d^2) := by
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (conditional_tail_excess hl hd) hb,
    mul_le_mul_of_nonneg_right hs (sq_nonneg z)]

/-- Recenter a conditional exponential square bound. -/
theorem conditional_tail_recenter (v m a : ℝ) :
    (v-m)^2 ≤ 2*(v-a)^2+2*(m-a)^2 := by
  linarith [sq_nonneg (v+m-2*a)]

/-- The extra score factor needs only second moments on time slabs. -/
theorem conditional_slab_product (h p : ℝ) :
    (1+h)*(1+h+p) ≤ 2*(1+h)^2+p^2 := by
  linarith [sq_nonneg (1+h-p), sq_nonneg (1+h), sq_nonneg p]

/-- Reciprocal logarithmic energy after the quadratic growth estimate. -/
theorem two_growth_reciprocal {y L C : ℝ} (hy : 1 ≤ y) (hc : 0 ≤ C) :
    C*(y^2+L^2) ≤ C*(1+L^2)*y^2 := by
  have h : 0 ≤ y^2-1 := by nlinarith
  linarith [mul_nonneg (mul_nonneg hc (sq_nonneg L)) h]

/-- Integrating-factor sign in the subcritical linear estimate. -/
theorem two_growth_weight {a b y L t v c : ℝ}
    (hab : a ≤ b) (hy : 0 ≤ y) (hl : 0 ≤ L)
    (hv : -(c*t)-a*(y+L) ≤ t*v) :
    -(c*t)-b*L ≤ t*v+b*y := by
  linarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hy hl)]

/-- The lower estimate on t times the logarithmic energy contradicts
any vanishing upper envelope along a sequence of positive times. -/
theorem two_growth_contradiction {t y f : ℕ → ℝ} {C : ℝ}
    (hc : 0 < C) (hy : ∀ n, 0 < y n)
    (hl : ∀ n, 1 / y n ≤ C*t n)
    (hu : ∀ n, t n*y n ≤ f n)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : False := by
  have hp : 0 < 1 / C := by positivity
  obtain ⟨n, hn⟩ := (hf.eventually (gt_mem_nhds hp)).exists
  have hsmall : f n < 1 / C := hn
  have hlo := (div_le_iff₀ (hy n)).mp (hl n)
  have hhi := (lt_div_iff₀ hc).mp hsmall
  linarith [mul_le_mul_of_nonneg_left (hu n) hc.le]

/-- Keep the Hellinger weight until after transfer of the variance.
Here h is the squared Hellinger distance and z the entropy square root. -/
theorem variance_hellinger_transfer {h z : ℝ} (hz : 0 ≤ z)
    (hf : h ≤ z^2) (hb : h ≤ 2) : h*z ≤ 2*z^2 := by
  by_cases hs : z ≤ 1
  · have h1 := mul_le_mul_of_nonneg_right hf hz
    linarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hs)]
  · have h2 := mul_le_mul_of_nonneg_right hb hz
    linarith [mul_nonneg hz (sub_nonneg.mpr (le_of_not_ge hs))]

/-- Divide the fixed-tilt bound only after controlling the log moment. -/
theorem variance_fixed_tilt {u p f v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v)
    (hp : u*p ≤ f+(Real.exp u-1)*v) :
    p ≤ f/u+Real.exp u*v := by
  have hpos : 0 < u := by linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (Real.exp_pos u).le hv)
  have h : p - Real.exp u*v ≤ f/u := by
    apply (le_div_iff₀ hpos).2
    linarith
  linarith
  
/-- The gap between the reciprocal lower bound and a backward
power bound still absorbs a logarithmic loss. -/
theorem variance_log_gap (x : ℝ) :
    Real.log x ≤ 8*(Real.exp (Real.log x / 8)-1) := by
  linarith [Real.add_one_le_exp (Real.log x / 8)]

/-- The spatial Gaussian cutoff must dominate the growing moment order. -/
theorem wing_cutoff_gap {m p : ℝ} (hm : (p-1)/2 < m) :
    0 < 1+2*m-p := by
  linarith

/-- After division by entropy, an exceptional price set still has
an exponentially small cost when the moment order dominates y. -/
theorem wing_entropy_trim {r y : ℝ} (hy : y ≤ r/2) :
    Real.exp (-r) / Real.exp (1-y) ≤ Real.exp (-r/2) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Remove the price tail in a high moment test. -/
theorem wing_moment_trim {r L M : ℝ} (ht : M ≤ Real.exp (-r)) (hp : 0 ≤ L-1+r) :
    M*(L-1+r)+Real.exp (-r) ≤ Real.exp (-r)*(L+r) := by
  linarith [mul_le_mul_of_nonneg_right ht hp]

/-- A contradiction requires only a subsequence of small backward bounds. -/
theorem wing_subsequence_conflict {t y C b : ℝ} (ht : 0 < t)
    (hl : C/t ≤ y) (hu : y ≤ b) (hs : t*b < C) : False := by
  have hc := (div_le_iff₀ ht).mp hl
  linarith [mul_le_mul_of_nonneg_left hu ht.le]

/-- Tilted minus ordinary mean equals variance over mean. -/
theorem wing_tilt_variance {n : ℝ} (hn : 0 < n) (second : ℝ) :
    second/n-n = (second-n^2)/n := by
  field_simp

/-- Subtract the marginal equation before taking absolute values. -/
theorem wing_moment_balance (beta db w dw n dn j dj l : ℝ) :
    db*w+beta*dw+dj+l*(beta*w+j)-n*(db+l*beta) =
      db*(w-n)+beta*(dw-dn)+dj+l*(beta*(w-n)+j)+beta*dn := by
  ring

/-- Keep half the favorable squared price score. -/
theorem wing_score_variance {a D : ℝ} (ha : 0 < a) (hd : 0 ≤ D)
    (l c : ℝ) :
    (a*l^2/2-c^2/(2*a))*D ≤ l*(a*l+c)*D := by
  apply mul_le_mul_of_nonneg_right _ hd
  field_simp
  linarith [sq_nonneg (a*l+c)]

/-- Bound the squared supremum from the interval mass and slope. -/
theorem wing_interval_mass {u i r M k : ℝ} (hr : 0 < r)
    (hi : 0 ≤ i) (hm : i/r ≤ M)
    (hu : u^2 ≤ (i/r)^2+2*k*i) :
    u^2 ≤ (M/r+2*k)*i := by
  have hh := mul_le_mul_of_nonneg_right hm (div_nonneg hi hr.le)
  calc
    u^2 ≤ (i/r)^2+2*k*i := hu
    _ ≤ M*(i/r)+2*k*i := by linarith
    _ = (M/r+2*k)*i := by ring

/-- Gaussian density drop between two separated outward endpoints. -/
theorem wing_gaussian_drop {x y r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hx : r ≤ x) (hg : d ≤ y-x) :
    2*r*d ≤ y^2-x^2 := by
  have hs : 2*r ≤ y+x := by linarith
  have h := mul_le_mul hs hg hd (by linarith : 0 ≤ y+x)
  linarith

/-- Integrated squared slope from a lower log ratio and the
Cauchy-Schwarz estimate on a block of length four h. -/
theorem wing_block_slope {h r l Q : ℝ} (hh : 0 < h) (hr : 0 ≤ r)
    (hl : r*h ≤ l) (hq : l^2 ≤ 4*h*Q) :
    r^2*h ≤ 4*Q := by
  have hs := mul_self_le_mul_self (mul_nonneg hr hh.le) hl
  apply le_of_mul_le_mul_left _ hh
  linarith

/-- Move a spatial supremum through the weighted block integral. -/
theorem wing_block_max {M e c Q I : ℝ} (hc : 0 < c) (hQ : c ≤ Q)
    (hi : 0 ≤ I) (hw : (M-e)*Q ≤ I) :
    M ≤ e+I/c := by
  by_cases hm : M ≤ e
  · exact hm.trans (le_add_of_nonneg_right (div_nonneg hi hc.le))
  · have h : M-e ≤ I/c := by
      apply (le_div_iff₀ hc).2
      exact (mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ M-e)).trans hw
    linarith

/-- Separate the cost of the large derivative-flow event. -/
theorem price_tail_half {d p q good bad : ℝ} (hd : 0 < d)
    (h : d/2*q ≤ good+bad) (hg : good ≤ d*p/8) (hb : bad ≤ d*p/8) :
    q ≤ p/2 := by
  apply le_of_mul_le_mul_left _ hd
  linarith

/-- Iterate the conditional one-step drop after the hitting-time reset. -/
theorem price_tail_iterate (Q : ℕ → ℝ) (h : ∀ i, Q (i+1) ≤ Q i/2)
    (n : ℕ) : Q n ≤ Q 0 * (1/2 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith [h n]

/-- Comparison of the first and last interval masses. -/
theorem price_tail_blocks {start firstEnd lastStart lastEnd z : ℝ}
    (hz : 0 ≤ z) (hf : firstEnd ≤ start/2)
    (hl : lastStart ≤ z*start) (he : 0 ≤ lastEnd) :
    lastStart-lastEnd ≤ 2*z*(start-firstEnd) := by
  linarith [mul_le_mul_of_nonneg_left hf hz]

/-- Loss caused by the absence of a squared radius in the score bound. -/
theorem price_tail_radius_cost {r : ℝ} (hr : 0 < r) (s k : ℝ) :
    s/r*(r^2+k) = s*r+s*k/r := by
  field_simp

/-- Local score absorption with a positive lower bound on the variance ratio. -/
theorem local_rise_absorb {c : ℝ} (hc : 0 < c) (x g : ℝ) :
    c*x^2/2-g^2/(2*c) ≤ c*x^2-x*g := by
  field_simp
  linarith [sq_nonneg (c*x-g)]

/-- A small gradient cost forces a high value to persist on the block. -/
theorem local_rise_persist {x y d a : ℝ} (hd : 0 < d)
    (hx : 2*d < x) (hxy : (x-y)^2 ≤ a) (ha : a ≤ d^2) :
    d ≤ y := by
  by_contra h
  have hp : 0 < (x-y-d)*(x-y+d) := mul_pos (by linarith) (by linarith)
  linarith

/-- After paying for the cutoff and gradients, a positive increase
is forced in the conditional first moment. -/
theorem local_rise_forced {c b a k : ℝ} (h : c ≤ 2*b+a+k)
    (ha : a ≤ c/4) (hk : k ≤ c/4) : c/4 ≤ b := by
  linarith

/-- A bounded mean cannot sustain the forced increase over a long block. -/
theorem local_rise_duration {r K c M u : ℝ} (hr : 0 < r)
    (hk : 2*M < c*K) (hl : c*K*r ≤ u) (hu : u ≤ 2*M*r) : False := by
  exact (not_lt_of_ge (hl.trans hu)) (mul_lt_mul_of_pos_right hk hr)

/-- In the squared-excess clock the denominator derivative is
one plus a small relative error. -/
theorem excess_clock_ratio {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (n w e b : ℝ) :
    (c/p)*((p*(w+e)*c-(n*c)*(p*(1+b)))/c^2) =
      w-n+e-n*b := by
  field_simp
  ring

/-- Enough intrinsic time elapses before physical time t+t^2. -/
theorem excess_clock_length {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (1:ℝ)/2 ≤ 1/t-1/(t+t^2) := by
  have he : 1/t-1/(t+t^2) = 1/(1+t) := by
    field_simp
    ring
  rw [he]
  have hp : 0 < 1+t := by linarith
  apply (le_div_iff₀ hp).2
  linarith

/-- A high tilted variance ratio persists in a Lipschitz clock. -/
theorem excess_clock_persist {u v d k r : ℝ}
    (hu : d ≤ u) (hv : u-v ≤ k*r) (hr : k*r ≤ d/2) :
    d/2 ≤ v := by
  linarith

/-- Transfer a forced increase to the unweighted conditional mean. -/
theorem excess_clock_transfer {N₀ N₁ n₀ n₁ e a : ℝ}
    (h₀ : n₀-N₀ ≤ e) (h₁ : N₁-n₁ ≤ e)
    (hr : a ≤ N₁-N₀) : a-2*e ≤ n₁-n₀ := by
  linarith

/-- Integrating the relative error against the excess clock. -/
theorem excess_average_cost {s D B R k e : ℝ} (hs : 0 < s)
    (he : 0 ≤ e) (hclock : k ≤ R/s) (hm : D/s^2 ≤ B+e*k) :
    D/s ≤ s*B+e*R := by
  have hh : D/s^2 ≤ B+e*(R/s) :=
    by linarith [mul_le_mul_of_nonneg_left hclock he]
  calc
    D/s = s*(D/s^2) := by field_simp
    _ ≤ s*(B+e*(R/s)) := mul_le_mul_of_nonneg_left hh hs.le
    _ = s*B+e*R := by field_simp

/-- Spatial increment of the compactified outward coordinate. -/
theorem excess_coordinate_step {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) :
    1/(1+l)-1/(1+(l+h)) ≤ h/(1+l)^2 := by
  have hp : 0 < 1+l := by linarith
  have hq : 0 < 1+(l+h) := by linarith
  field_simp
  linarith [sq_nonneg h]

/-- Compatibility of the two mesh inequalities. -/
theorem excess_mesh_gap {a g : ℝ} (ha : 0 < a)
    (hg : g < a^2/(1+a)) : g/a < a-g := by
  have hp : 0 < 1+a := by linarith
  have h := (lt_div_iff₀ hp).mp hg
  apply (div_lt_iff₀ ha).2
  linarith

/-- Absorb the endpoint smoothing term on the last short time interval. -/
theorem linear_clock_smoothing {s c k : ℝ} (hs : 0 ≤ s)
    (hk : k ≤ 1/2) (hb : s ≤ c+k*s) : s ≤ 2*c := by
  linarith [mul_le_mul_of_nonneg_right hk hs]

/-- Cutting the derivative flow before taking the threshold limit. -/
theorem linear_clock_tilt (x K p : ℝ) (hp : 1 ≤ p) :
    Real.exp x ≤ Real.exp K + Real.exp (-(p-1)*K+p*x) := by
  by_cases h : x ≤ K
  · exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hx : x ≤ -(p-1)*K+p*x := by
      linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (le_of_not_ge h))]
    exact (Real.exp_le_exp.mpr hx).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- The two successive tail bounds imply a quadratic time scale. -/
theorem linear_clock_speed {C Q P k t : ℝ} (hc : 0 < C)
    (hk : 0 < k) (ht : 0 < t)
    (h1 : C ≤ k*t*Q) (h2 : Q ≤ k*t*P) :
    1/(k*t)^2 ≤ P/C := by
  apply (div_le_div_iff₀ (by positivity : 0 < (k*t)^2) hc).2
  linarith [mul_le_mul_of_nonneg_left h2 (mul_pos hk ht).le]

/-- Only upward errors of the excess-weighted mean need control. -/
theorem linear_clock_one_sided {N n D r e : ℝ} (he : N-n ≤ e)
    (hr : 0 ≤ r) : r*(D-e) ≤ r*(D+n-N) := by
  apply mul_le_mul_of_nonneg_left _ hr
  linarith

/-- The antiderivative of the transformed price drift removes
the first-order tilt term in the generator. -/
theorem wing_tilt_generator (A B dB l : ℝ) :
    -l^2/2 + A*(B*(l-B)+((l-B)^2-dB)/2) =
      (A-1)*l^2/2-A*((B^2+dB)/2) := by
  ring

/-- Gaussian completion of the square in the corrected price test. -/
theorem wing_tilt_gaussian {u : ℝ} (hu : 0 < u) (z l : ℝ) :
    -z^2/(2*u)+l*z-l^2*u/2 = -(z-l*u)^2/(2*u) := by
  field_simp
  ring

/-- Integrating the signed balance leaves an inverse squared tilt. -/
theorem wing_tilt_integrated {l I a b r M : ℝ} (hl : l ≠ 0)
    (h : b-a = l^2*I/2+r) (ha : 0 ≤ a) (hb : b ≤ M) :
    I ≤ 2*(M-r)/l^2 := by
  apply (le_div_iff₀ (sq_pos_of_ne_zero hl)).2
  linarith

/-- A spatial modulus turns a length estimate into a bound on
the fraction of exceptional times. -/
theorem wing_spike_fraction {d h p I : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hi : d*h*p ≤ I) : p ≤ I/(d*h) := by
  apply (le_div_iff₀ (mul_pos hd hh)).2
  linarith


/-- Conditional drift of the normalized exponential test separates
the variance from the covariance with the target. -/
theorem target_tilt_split (aD an a n f g l : ℝ) :
    (l^2-l)/2*(aD+an)+f+l*g-n*((l^2-l)/2*a) =
      (l^2-l)/2*(aD+(an-a*n))+f+l*g := by
  ring

/-- Absorb the target covariance using its squared bound and
the cost of differentiating the tilted price mean. -/
theorem target_tilt_absorb {c v K : ℝ} (h : c^2 ≤ K^2*v)
    {r : ℝ} (hr : 0 < r) : 2*c ≤ r+K^2*v/r := by
  have hh : 2*c-r ≤ K^2*v/r := by
    apply (le_div_iff₀ hr).2
    linarith [sq_nonneg (c-r)]
  linarith


/-- Integrating the signed target covariance bound with a common
Young parameter. The mass of the integration domain is finite. -/
theorem target_tilt_average {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d v : Ω → ℝ}
    (hd : Integrable d μ) (hv : Integrable v μ)
    {A B : ℝ} (h : ∀ x, d x ≤ A + B*v x) :
    (∫ x, d x ∂μ) ≤ μ.real Set.univ * A + B * ∫ x, v x ∂μ := by
  have ha : Integrable (fun _ : Ω => A) μ := integrable_const A
  have ht := integral_mono hd (ha.add (hv.const_mul B)) (fun x => h x)
  simpa only [Pi.add_apply, integral_add ha (hv.const_mul B),
    integral_const, smul_eq_mul, integral_const_mul] using ht


/-- The spatial scale used in the obstruction to ordinary price tilts. -/
noncomputable def bumpScale (x : ℝ) : ℝ :=
  x + 1/(2*(1+(x-10)^2)) - 1/202

theorem bump_slope_bounds (u : ℝ) :
    1/2 ≤ 1-u/(1+u^2)^2 ∧ 1-u/(1+u^2)^2 ≤ 3/2 := by
  constructor <;> field_simp <;>
    linarith [sq_nonneg (u-1), sq_nonneg (u+1), sq_nonneg u, sq_nonneg (u^2)]

theorem bump_gap_center :
    3 < (bumpScale 10)^2 -
      ((bumpScale (10-1))^2+(bumpScale (10+1))^2)/2 := by
  norm_num [bumpScale]

theorem bump_gap_near :
    ∀ᶠ x : ℝ in nhds 10, 3 < (bumpScale x)^2 -
      ((bumpScale (x-1))^2+(bumpScale (x+1))^2)/2 := by
  have hc : Continuous bumpScale := by
    unfold bumpScale
    fun_prop (disch := intro x; positivity)
  have h : Continuous (fun x : ℝ => (bumpScale x)^2 -
      ((bumpScale (x-1))^2+(bumpScale (x+1))^2)/2) := by
    fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds bump_gap_center)

/-- The affine tilt cancels from the gap between a point and
the average of its two translates. -/
theorem affine_tilt_gap {t m l r : ℝ} (ht : 0 < t)
    (hg : 3 < m-(l+r)/2) (x k : ℝ) :
    k*x-m/(2*t)+3/(2*t) <
      ((k*(x-1)-l/(2*t))+(k*(x+1)-r/(2*t)))/2 := by
  field_simp
  linarith

theorem tilt_translate_bound {a b c d : ℝ} (h : a+d ≤ (b+c)/2) :
    Real.exp a ≤ Real.exp (-d) * (Real.exp b + Real.exp c) := by
  rw [← div_le_iff₀' (Real.exp_pos _), ← Real.exp_sub]
  rcases le_total b c with hbc | hbc
  · exact (Real.exp_le_exp.mpr (by linarith : a - -d ≤ c)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by linarith : a - -d ≤ b)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem tilt_translate_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f l r : Ω → ℝ} {K : ℝ} (hk : 0 ≤ K) (hf : Integrable f μ)
    (hl : Integrable l μ) (hr : Integrable r μ)
    (hp : ∀ x, f x ≤ K*(l x+r x))
    (hL : (∫ x, l x ∂μ) ≤ 1) (hR : (∫ x, r x ∂μ) ≤ 1) :
    (∫ x, f x ∂μ) ≤ 2*K := by
  have h := integral_mono hf ((hl.add hr).const_mul K) hp
  simp only [Pi.add_apply, integral_const_mul, integral_add hl hr] at h
  linarith [mul_le_mul_of_nonneg_left hL hk, mul_le_mul_of_nonneg_left hR hk]


/-- The score of a translated Gaussian controls the ratio of
the translated mass to the original mass by Jensen. -/
theorem gaussian_window_shift {v : ℝ} (hv : 0 < v) (x y h : ℝ) :
    -(x-(y+h))^2/(2*v) - (-(x-y)^2/(2*v)) =
      -h*((y-x)/v)-h^2/(2*v) := by
  field_simp
  ring

/-- Absorb the price drift in the derivative of the logarithmic mass. -/
theorem gaussian_window_drift (u e : ℝ) :
    u^2/2-e^2/2 ≤ u^2-e*u := by
  linarith [sq_nonneg (u-e)]

/-- Express the normalized price variance as a derivative in the center. -/
theorem gaussian_window_variance (m q y : ℝ) :
    -(y*m-q)+m*(y-m) = q-m^2 := by ring

/-- Lower bound on the posterior mean score from a hazard bound.
The scaled window is much wider than the time step. -/
theorem gaussian_window_hazard {r L : ℝ} (hr : 0 < r)
    (h : 2*r*L+1/8 ≥ 1/2) : 1/(8*r) ≤ L := by
  apply (div_le_iff₀ (by positivity : 0 < 8*r)).2
  linarith

theorem gaussian_window_cost {s r : ℝ} (hs : 0 < s)
    (h : r^4 = s^3) :
    (r^2/s)^2 = s := by
  field_simp
  linarith


/-- The entropy derivative for the scaled price hazard. -/
theorem hazard_entropy_flux {r : ℝ} (hr : 0 ≤ r) (s a b g : ℝ) :
    (2/(1+r)^3)*g*(s*a*g+s*b*r-a*r^2) =
      2*s*a*g^2/(1+r)^3 + 2*s*b*r*g/(1+r)^3 -
      2*a*r*g/(1+r)^2 + 2*a*r*g/(1+r)^3 := by
  have hp : 0 < 1+r := by linarith
  field_simp
  ring

/-- A primitive of the quadratic transport contribution is controlled
by a function of linear growth. -/
theorem hazard_transport_bound {r : ℝ} (hr : 0 ≤ r) :
    2*r^2/(1+r)^3 ≤ 2 := by
  have hp : 0 < 1+r := by linarith
  apply (div_le_iff₀ (by positivity : 0 < (1+r)^3)).2
  linarith [sq_nonneg r, pow_nonneg hr 3]

/-- Recover the hazard difference where both hazards are bounded. -/
theorem hazard_inverse_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x-y = (1+x)*(1+y)*(1/(1+y)-1/(1+x)) := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1+y := by linarith
  field_simp
  ring

/-- An exponential local density times a Gaussian gives a shifted kernel. -/
theorem hazard_window_square {A : ℝ} (ha : 0 < A) (u r : ℝ) :
    -u^2/(2*A^2)-r*u = -(u+A^2*r)^2/(2*A^2)+A^2*r^2/2 := by
  field_simp
  ring

/-- Averaging translated windows does not require derivatives of the
tested bounded function. -/
theorem hazard_test_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f k j : Ω → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M)
    (hi : Integrable (fun x => f x * (k x-j x)) μ)
    (hj : Integrable (fun x => |k x-j x|) μ) :
    |∫ x, f x * (k x-j x) ∂μ| ≤ M * ∫ x, |k x-j x| ∂μ := by
  rw [← integral_const_mul]
  apply le_trans (abs_integral_le_integral_abs)
  apply integral_mono hi.abs (hj.const_mul M)
  intro x
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)


/-- Leading terms after testing the joint first moment by the
reciprocal of the price tail, including its time derivative. -/
theorem reciprocal_tail_split (a b e n w r g s : ℝ) :
    r*(a*w*(r^2+s*g-e*s*r)-n*(a*r^2-s*a*g-s*b*r)) =
      a*r^3*(w-n)+s*a*r*(w+n)*g+s*(b*n-e*a*w)*r^2 := by
  ring

/-- The outgoing cutoff makes the transport entropy flux nonpositive. -/
theorem reciprocal_tail_outflow {a d p r L : ℝ} (ha : 0 ≤ a)
    (hd : d ≤ 0) (hp : p ≤ r^2*L) :
    a*d*(r^2*L-p) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hd)
    (sub_nonneg.mpr hp)

/-- Split the spatial derivative cost into the entropy dissipation
and a cubic moment. -/
theorem reciprocal_tail_young {r : ℝ} (hr : 0 ≤ r) (g : ℝ) :
    2*r*|g| ≤ g^2/(1+r)+(1+r)^3 := by
  have hp : 0 < 1+r := by linarith
  have hs := sq_nonneg (|g|-r*(1+r))
  rw [sub_sq, sq_abs] at hs
  have hx : 0 ≤ (1+r)^2*(1+2*r) := by positivity
  have h : 2*r*|g|-(1+r)^3 ≤ g^2/(1+r) := by
    apply (le_div_iff₀ hp).2
    linarith
  linarith

/-- From a cubic-weighted estimate to an unweighted variance bound. -/
theorem reciprocal_tail_remove {c r d : ℝ} (hc : 0 ≤ c)
    (hr : c ≤ r) (hd : 0 ≤ d) : c^3*d ≤ r^3*d := by
  gcongr

/-- Integrate the pointwise lower bound on the weighted cost. -/
theorem reciprocal_tail_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f r : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Integrable f μ) (hr : ∀ x, c ≤ r x) (hp : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => (r x)^3*f x) μ) :
    (∫ x, f x ∂μ) ≤ (∫ x, (r x)^3*f x ∂μ)/c^3 := by
  apply (le_div_iff₀ (by positivity : 0 < c^3)).2
  rw [mul_comm, ← integral_const_mul]
  exact integral_mono (hf.const_mul _) hi
    (fun x => reciprocal_tail_remove hc.le (hr x) (hp x))


/-- Residual outside a symmetric interval, cubed in the entropy test. -/
noncomputable def flatResidual (d x : ℝ) : ℝ := x - max (-d) (min d x)

theorem flat_residual_order {x y d : ℝ} (hd : 0 ≤ d) (hy : y ≤ x) :
    0 ≤ flatResidual d x - flatResidual d y ∧
    x-y-2*d ≤ flatResidual d x - flatResidual d y := by
  unfold flatResidual
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem cube_difference_lower {a b : ℝ} (h : 0 ≤ a-b) :
    (a-b)^3 ≤ 4*(a^3-b^3) := by
  linarith [mul_nonneg h (sq_nonneg (a+b))]

theorem flat_fourth_ordered {x y d : ℝ} (hd : 0 ≤ d) (hy : y ≤ x) :
    (x-y)^4 ≤ 32*((x-y)*((flatResidual d x)^3-(flatResidual d y)^3)) +
      16*d^2*(x-y)^2 := by
  obtain ⟨hp, hl⟩ := flat_residual_order hd hy
  have hc := cube_difference_lower hp
  have hx := sub_nonneg.mpr hy
  by_cases h : 4*d ≤ x-y
  · have hb : (x-y)^3 ≤ (2*(flatResidual d x-flatResidual d y))^3 := by
      gcongr
      linarith
    have hh : (x-y)^3 ≤ 32*((flatResidual d x)^3-(flatResidual d y)^3) := by
      linarith
    linarith [mul_le_mul_of_nonneg_left hh hx,
      mul_nonneg (sq_nonneg d) (sq_nonneg (x-y))]
  · have hb : (x-y)^2 ≤ (4*d)^2 := by
      gcongr
      linarith
    have hn : 0 ≤ (flatResidual d x)^3-(flatResidual d y)^3 := by
      linarith [pow_nonneg hp 3]
    linarith [mul_nonneg hx hn, mul_le_mul_of_nonneg_right hb (sq_nonneg (x-y))]

theorem flat_fourth {d : ℝ} (hd : 0 ≤ d) (x y : ℝ) :
    (x-y)^4 ≤ 32*((x-y)*((flatResidual d x)^3-(flatResidual d y)^3)) +
      16*d^2*(x-y)^2 := by
  rcases le_total y x with h | h
  · exact flat_fourth_ordered hd h
  · linarith [flat_fourth_ordered hd h]


/-- Conditional fourth moment estimate after centering. The first
integral on the right is a covariance when m is the mean of X. -/
theorem flat_fourth_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℝ} (hd : 0 ≤ d) (X : Ω → ℝ) (m k : ℝ)
    (h4 : Integrable (fun x => (X x-m)^4) μ)
    (h2 : Integrable (fun x => (X x-m)^2) μ)
    (hc : Integrable (fun x => (X x-m)*
      (flatResidual d (X x-k)^3-flatResidual d (m-k)^3)) μ) :
    (∫ x, (X x-m)^4 ∂μ) ≤
      32*(∫ x, (X x-m)*(flatResidual d (X x-k)^3-flatResidual d (m-k)^3) ∂μ)
      + (16*d^2)*(∫ x, (X x-m)^2 ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hc.const_mul 32) (h2.const_mul (16*d^2))]
  apply integral_mono h4 ((hc.const_mul 32).add (h2.const_mul (16*d^2)))
  intro x
  have hh := flat_fourth hd (X x-k) (m-k)
  rw [show X x-k-(m-k) = X x-m by ring] at hh
  exact hh

/-- Exponentially decreasing spatial tests absorb the cubic
transport cost of the quadratic hazard entropy on the positive ray. -/
theorem hazard_cubic_sign {a L b : ℝ} (h : -2*L*a ≤ b) :
    -L*a*(2/3)-b/3 ≤ 0 := by
  linarith


/-- Separate the conditional variance in the weighted acceleration. -/
theorem peak_weighted_split {n : ℝ} (hn : 0 < n) (j N : ℝ) :
    j/n-N = (j-n^2)/n + (n-N) := by
  field_simp
  ring

/-- Recenter the second moment at the current tilted mean. -/
theorem peak_recenter (j n a : ℝ) :
    j - 2*a*n+a^2 = (j-n^2)+(n-a)^2 := by ring

/-- A positive initial weighted moment persists on the short interval. -/
theorem peak_weighted_persist {M M₀ h d e : ℝ}
    (hi : d ≤ M₀) (hl : M₀-M ≤ h) (hh : h ≤ d/4) (he : e ≤ d/4) :
    d/2 ≤ M-e := by linarith

/-- Transfer a rise of the localized ratio to a spatial test. -/
theorem peak_test_rise {x y u v p q d : ℝ}
    (h : d ≤ y-x) (hx : u-x ≤ d/8) (hy : y-v ≤ d/8)
    (hu : p-u ≤ d/8) (hv : v-q ≤ d/8) :
    d/2 ≤ q-p := by linarith

/-- Count starting times of a fixed positive rise via an integrated
bound on variation over all forward intervals. -/
theorem peak_duration_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a L : ℝ} (ha : 0 < a)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : ∀ x, a*f x ≤ g x) (hb : (∫ x, g x ∂μ) ≤ L) :
    (∫ x, f x ∂μ) ≤ L/a := by
  apply (le_div_iff₀ ha).2
  rw [mul_comm, ← integral_const_mul]
  exact (integral_mono (hf.const_mul a) hg hp).trans hb


/-- The radial time scale of a distant price peak is never longer
than the central one. -/
theorem ray_time_scale {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (t/(1+x))^2 ≤ t^2 := by
  have hp : 0 < 1+x := by linarith
  have hh : t/(1+x) ≤ t := by
    apply (div_le_iff₀ hp).2
    linarith [mul_nonneg ht hx]
  simpa only [sq] using mul_self_le_mul_self (div_nonneg ht hp.le) hh

/-- Detect an increase using the same representative at both dates. -/
theorem ray_detect_rise {x y u v d : ℝ}
    (h : d ≤ y-x) (hx : |x-u| ≤ d/4) (hy : |y-v| ≤ d/4) :
    d/2 ≤ v-u := by
  have a := (abs_le.mp hx).1
  have b := (abs_le.mp hy).2
  linarith

/-- A finite collection of varying tests controls the measure of
all starts, regardless of which test detects each start. -/
theorem ray_finite_detection {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ι) (f : Ω → ℝ) (g : ι → Ω → ℝ)
    (hf : Integrable f μ) (hg : ∀ i ∈ I, Integrable (g i) μ)
    (hpos : ∀ i ∈ I, ∀ x, 0 ≤ g i x)
    (hdet : ∀ x, f x ≤ 0 ∨ ∃ i ∈ I, f x ≤ g i x) :
    (∫ x, f x ∂μ) ≤ ∑ i ∈ I, ∫ x, g i x ∂μ := by
  rw [← integral_finsetSum I hg]
  apply integral_mono hf (integrable_finsetSum I hg)
  intro x
  rcases hdet x with h | ⟨i, hi, h⟩
  · exact h.trans (Finset.sum_nonneg fun j hj => hpos j hj x)
  · exact h.trans (Finset.single_le_sum (f := fun j => g j x)
      (fun j hj => hpos j hj x) hi)


/-- Transfer a strict tail drop through a coupling. The loss is
charged against the lower tail at the nearer threshold. -/
theorem ray_drop_coupling {p q P Q err : ℝ} (hd : q*4 ≤ p) (h2 : Q ≤ q+err)
    (h1 : p ≤ P+err) (he : 8*err ≤ p) (herr : 0 ≤ err) :
    2*Q ≤ P := by
  linarith

/-- After a first passage the available time only decreases. -/
theorem ray_reset_step {k u t x : ℝ} (hk : 0 ≤ k) (hu : u ≤ t)
    (hx : 0 < x) : k*u/x ≤ k*t/x := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hk) hx.le

/-- A geometric drop after one price step bounds the excess
integral by twice the contribution of the first step. -/
theorem ray_excess_step {E h q : ℝ} (hE : E ≤ h*q+E/2) :
    E ≤ 2*h*q := by linarith

/-- A lower bound on the derivative controls total variation
via the endpoint contribution and the negative variation. -/
theorem ray_negative_cost {v c : ℝ} (hc : 0 ≤ c) (h : -c ≤ v) :
    |v| ≤ v+2*c := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The extra spatial net points and variation on distant annuli
are compensated by the shorter time required for a rise. -/
theorem ray_count_cancel {R s : ℝ} (hr : 0 < R) (hs : 0 < s) (k : ℝ) :
    (R*k)^2*(s/R)^2/s = s*k^2 := by
  field_simp

/-- Only upward increments need to be transported to a finite price.
The proxy can be chosen after observing both dates. -/
theorem ray_increment_proxy {u v a b A B d : ℝ} (rise : d ≤ v-u)
    (proxy : v-u ≤ b-a+d/4) (left : |A-a| ≤ d/8)
    (right : |B-b| ≤ d/8) : d/2 ≤ B-A := by
  linarith [(abs_le.mp left).2, (abs_le.mp right).1]

/-- Compactness modulo spatial offsets suffices for increment transfer.
The offset cancels even if it has no limit at infinity. -/
theorem ray_offset_cancel {u v a b offset d : ℝ}
    (left : |u-a-offset| ≤ d/8) (right : |v-b-offset| ≤ d/8) :
    v-u ≤ b-a+d/4 := by
  linarith [(abs_le.mp left).1, (abs_le.mp right).2]

/-- Integrated detection allows a time-dependent choice of price
and a family of tests whose cardinality may depend on the slab. -/
theorem ray_increment_budget {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ι) (f : Ω → ℝ) (g : ι → Ω → ℝ) (d cost : ℝ)
    (hf : Integrable f μ) (hg : ∀ i ∈ I, Integrable (g i) μ)
    (hpos : ∀ i ∈ I, ∀ x, 0 ≤ g i x)
    (budget : ∀ i ∈ I, (∫ x, g i x ∂μ) ≤ cost)
    (det : ∀ x, f x ≤ 0 ∨ (f x ≤ d/2 ∧ ∃ i ∈ I, d/2 ≤ g i x)) :
    (∫ x, f x ∂μ) ≤ I.card * cost := by
  have H := ray_finite_detection (μ := μ) I f g hf hg hpos (by
    intro x
    rcases det x with h | ⟨h, i, hi, hgi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h.trans hgi⟩)
  exact H.trans ((Finset.sum_le_sum budget).trans (by simp))

/-- Local score transfer. A conditional entropy cost multiplied
by the squared Hellinger distance costs at most twice the entropy. -/
theorem local_score_transfer {g F J A : ℝ} (hg : 0 ≤ g) (hu : g ≤ 2)
    (hf : 0 ≤ F) (h : J ≤ A+F) : g*J ≤ g*A+2*F := by
  calc
    _ ≤ g*(A+F) := mul_le_mul_of_nonneg_left h hg
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hu hf]

/-- Absorb the logarithm of the normalized spatial supremum
through a free positive scale. -/
theorem local_log_absorb {z a b : ℝ} (hz : 0 < z) (ha : 0 < a)
    (h : z ≤ a*(1+b)) : Real.log z ≤ Real.log a+b := by
  have hh : z/a ≤ 1+b := (div_le_iff₀ ha).mpr (by linarith)
  have hl := Real.log_le_sub_one_of_pos (div_pos hz ha)
  rw [Real.log_div hz.ne' ha.ne'] at hl
  linarith

/-- On the crossing band the inner region and the shell
each consume at most a quarter of the scaled entropy. -/
theorem shell_barrier_slope {t y dy cost inner shell : ℝ}
    (ht : 0 < t) (h : -(t^2*dy) ≤ inner+shell+t*cost)
    (hi : 4*inner ≤ t*y) (hs : 4*shell ≤ t*y) (hy : 0 ≤ y) :
    -cost ≤ y+t*dy := by
  apply le_of_mul_le_mul_left _ ht
  nlinarith [mul_nonneg ht.le hy]

/-- An integrated lower derivative bound rules out a downward
crossing in forward time even with exceptional score times. -/
theorem shell_no_crossing {lo early late loss : ℝ}
    (hl : 2*lo ≤ early) (hr : late ≤ lo) (he : loss < lo)
    (hi : early ≤ late+loss) : False := by
  linarith

/-- Taking a logarithm of the scaled entropy leaves a positive
drift to pay for full dyadic intervals. -/
theorem shell_log_drift {t z dz k err : ℝ} (ht : 0 < t) (hz : 0 < z)
    (h : z/2 ≤ t*dz+k*z+t*err) :
    (1/2-k)/t-err/z ≤ dz/z := by
  field_simp
  linarith

/-- Only one incomplete dyadic interval needs to be charged.
The favorable drift pays for every complete interval. -/
theorem shell_dyadic_charge {mass duration block : ℝ} {n : ℕ}
    (hm : mass ≤ (n+1 : ℝ)*block) (hb : block ≤ Real.log 2/2)
    (hd : (n : ℝ)*Real.log 2 ≤ duration) :
    mass-duration/2 ≤ block := by
  have hn := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- No crossing when the last partial interval and the integrated
localization error cost less than the log width of the band. -/
theorem shell_dyadic_no_cross {mass duration err early late : ℝ}
    (h : early-late ≤ mass-duration/2+err)
    (hc : mass-duration/2 ≤ Real.log 2/4)
    (he : err < Real.log 2/2) (hw : Real.log 2 ≤ early-late) : False := by
  have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  linarith

/-- Transfer a conditional second moment into a variance bound
when the multiplier is flat on a large factor interval. -/
theorem shell_flat_interval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Ω → ℝ) (r b : ℝ) (hr : 0 < r)
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (flat : ∀ x, |g x| ≤ r → f x = 0)
    (bound : ∀ x, |f x| ≤ b) :
    r^2 * (∫ x, f x ^ 2 ∂μ) ≤ b^2 * (∫ x, g x ^ 2 ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hf.const_mul _) (hg.const_mul _)
  intro x
  change r^2 * f x ^ 2 ≤ b^2 * g x ^ 2
  by_cases h : |g x| ≤ r
  · rw [flat x h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · have h1 : r^2 ≤ g x ^ 2 := by
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ hr.le (le_of_not_ge h) 2
    have h2 : f x ^ 2 ≤ b^2 := by
      rw [← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound x) 2
    rw [mul_comm (b^2)]
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)

/-- Local comparison on an outward interval of length s/B
gives an upper bound on the scaled hazard. -/
theorem hazard_local_upper {s B q Q C : ℝ} (hQ : 0 < Q) (hB : 0 < B)
    (h : s/B*q ≤ C*Q) : s*q/Q ≤ C*B := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hB] at h
  rw [div_le_iff₀ hQ]
  exact h.trans_eq (by ring)

/-- Use the spatial mass and the square of the hazard bound,
keeping the exceptional score term linear. -/
theorem hazard_cube_split {r R u : ℝ} (hr : 0 ≤ r)
    (h : r ≤ R+u) : r^3 ≤ (2*R^2+2*u^2)*r := by
  have hh : r^2 ≤ (R+u)^2 := pow_le_pow_left₀ hr h 2
  have ha : r^2 ≤ 2*R^2+2*u^2 := by nlinarith [sq_nonneg (R-u)]
  exact (show r^3 = r^2*r by ring).trans_le (mul_le_mul_of_nonneg_right ha hr)

/-- Product of the cubic moment and the weighted gradient cost. -/
theorem hazard_mixed_square {s R X A B : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hX : X^2 ≤ A*B)
    (hA : s*A ≤ R^3) (hB : B ≤ R^4) :
    (s*X)^2 ≤ s*R^7 := by
  have h := mul_le_mul hA hB hb ((mul_nonneg hs ha).trans hA)
  calc
    _ = s*(s*X^2) := by ring
    _ ≤ s*(s*(A*B)) := by gcongr
    _ = s*((s*A)*B) := by ring
    _ ≤ s*(R^3*R^4) := mul_le_mul_of_nonneg_left h hs
    _ = _ := by ring

/-- Absorb the variance-dependent part of the hazard derivative
against the main cubic production and the scalar dissipation. -/
theorem hazard_variance_absorb {s r D v : ℝ} (hr : 0 < r) (hd : 0 ≤ D) :
    s*r*D*v ≤ r^3*D/2 + s^2*D*v^2/(2*r) := by
  field_simp
  nlinarith [mul_nonneg hd (sq_nonneg (r^2-s*v))]

/-- A fixed center survives a displacement with bounded quadratic
cost. This allows a curvature-weighted moment to persist. -/
theorem peak_fixed_center {x y c : ℝ} :
    (x-c)^2 / 2 - (y-x)^2 ≤ (y-c)^2 := by
  nlinarith [sq_nonneg (2*y-x-c)]

/-- Recenter the persistent curvature moment at the current mean. -/
theorem peak_recenter_loss {J D offset loss : ℝ}
    (hj : J ≤ D+offset) (ho : offset ≤ loss) : J-loss ≤ D := by
  linarith

/-- A loss small relative to the inverse square of the radius
can be paid before transferring the rise to a spatial net. -/
theorem peak_net_rise {A B a b c R : ℝ}
    (h : c ≤ R^2*(b-a)) (ha : R^2*|A-a| ≤ c/4)
    (hb : R^2*|B-b| ≤ c/4) : c/2 ≤ R^2*(B-A) := by
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (A-a)) (sq_nonneg R)
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (B-b)) (sq_nonneg R)
  linarith

/-- Inverse-square rise, cubic net size and quadratic variation
budget on one shell, with gradient bound L. -/
theorem narrow_peak_count {R s : ℝ} (hr : 0 < R) (hs : 0 < s) (L : ℝ) :
    (R^3*L)*(R^2*L)*(s/R)^2*R^2/s = s*R^5*L^2 := by
  field_simp

/-- Subtract a multiple of the normalized third moment.
The logarithmic derivative of the denominator cancels. -/
theorem excess_corrected_derivative {N H k L e f b : ℝ}
    (hL : 0 ≤ L) (hN : -e - L*k*H ≤ N)
    (hH : b ≤ f-k*H) : -(e+L*f) ≤ N-L*b := by
  linarith [mul_le_mul_of_nonneg_left hH hL]

/-- The first overshoot divided by the second moment is
controlled by the square root of the tail clock. -/
theorem excess_ratio_clock {q m n : ℝ} (hn : 0 < n)
    (h : m^2 ≤ q*n) : (m/n)^2 ≤ q/n := by
  field_simp
  linarith

/-- Integrated squared ratio and slab length yield linear growth
in the shell radius. -/
theorem excess_linear_budget {s R X Y : ℝ} (hr : 0 ≤ R)
    (h : X^2 ≤ s*Y) (hy : s*Y ≤ R^2) : X ≤ R := by
  nlinarith

/-- The corrected variation budget saves one power of radius. -/
theorem corrected_narrow_count {R s : ℝ} (hr : 0 < R) (hs : 0 < s) (L : ℝ) :
    (R^3*L)*(R*L)*(s/R)^2*R^2/s = s*R^4*L^2 := by
  field_simp

/-- Cancellation for an outward test whose derivative is 1+e*w. -/
theorem outward_product_cancel (w e a nx nxx nt : ℝ) :
    2*w*nt+a*(2*(1+e*w)*nx+w*nxx-e*w*nx) =
      w*(2*nt+a*nxx)+a*(1+(1+e*w))*nx := by ring

/-- Only an upper parabolic defect and the positive outward slope
enter the upper bound. -/
theorem outward_one_sided {w v a p K nx L : ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hp : p ≤ K) (hn : nx ≤ L) :
    w*p+a*(1+v)*nx ≤ w*K+a*(1+v)*L := by
  have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ a*(1+v) by positivity)
  linarith [mul_le_mul_of_nonneg_left hp hw]

/-- An exponential overshoot is absorbed by the tail ratio. -/
theorem outward_overshoot {B Q k : ℝ} (hb : B ≤ k*(Q+B))
    (hk : k ≤ 1/2) (hB : 0 ≤ B) : B ≤ 2*k*Q := by
  nlinarith [mul_le_mul_of_nonneg_right hk hB]

/-- An upper tangent bound at an inward point controls positive
outward slopes without assuming a full gradient bound. -/
theorem inward_upper_tangent {n m nx h K M : ℝ} (hh : 0 < h)
    (ht : m ≤ n-h*nx+K*h^2/2) (hm : n-m ≤ M) :
    nx ≤ M/h+K*h/2 := by
  field_simp
  linarith

/-- After one spatial integration by parts the derivative of
the test cancels, leaving only the first derivative of the mean. -/
theorem outward_first_order (a q da dq w v nx : ℝ) :
    a*q*(1+v)*nx-(w*(da*q+a*dq)+v*a*q)*nx =
      (a*q-w*(da*q+a*dq))*nx := by ring

/-- Weighted Cauchy estimate for the temporal term. -/
theorem outward_time_square {s z X m b E : ℝ}
    (hz : 0 < z) (he : 0 ≤ E)
    (hb : 0 ≤ b) (hm : m ≤ s^2) (hk : b ≤ s*z)
    (hx : X^2 ≤ m*b*(E/z)) : X^2 ≤ s^3*E := by
  calc
    _ ≤ m*b*(E/z) := hx
    _ ≤ (s^2)*(s*z)*(E/z) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hm hk hb (sq_nonneg _)) (div_nonneg he hz.le)
    _ = _ := by field_simp

/-- The spatial score term has one less power of time in norm. -/
theorem outward_score_square {s z X m b E : ℝ}
    (hz : 0 < z) (he : 0 ≤ E) (hb : 0 ≤ b)
    (hm : m ≤ z^2) (hk : b ≤ s*z)
    (hx : X^2 ≤ m*b*(E/z^3)) : X^2 ≤ s*E := by
  calc
    _ ≤ m*b*(E/z^3) := hx
    _ ≤ z^2*(s*z)*(E/z^3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hm hk hb (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp

/-- Split the endpoint product using a conditional covariance.
Only the forecast increment has to be controlled from above. -/
theorem forecast_split (joint w1 w0 n1 n0 c : ℝ) :
    joint-c*w1-w0*(n0-c) =
      (joint-w1*n1)+w1*(n1-n0)+(w1-w0)*(n0-c) := by ring

/-- A nonnegative test preserves a one-sided forecast error. -/
theorem forecast_upper {w1 w0 n1 n0 c eps osc : ℝ}
    (hw : 0 ≤ w1) (hm : w0 ≤ w1) (hn : n1-n0 ≤ eps)
    (hc : n0-c ≤ osc) :
    w1*(n1-n0)+(w1-w0)*(n0-c) ≤ w1*eps+(w1-w0)*osc :=
  add_le_add (mul_le_mul_of_nonneg_left hn hw)
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hm))

/-- The covariance costs one power of radius, the forecast two. -/
theorem forecast_scale {t R : ℝ} (hr : 0 < R) (eps : ℝ) :
    (t/R)*t*(eps/R)+t^2*(eps/R^2) = 2*eps*(t/R)^2 := by
  field_simp
  ring

/-- Local curvature production contradicts the endpoint budget. -/
theorem forecast_contradiction {delta mass gain loss : ℝ}
    (hm : 0 < mass) (hl : loss < delta)
    (h1 : delta*mass ≤ gain) (h2 : gain ≤ loss*mass) : False :=
  (not_lt_of_ge (h1.trans h2)) (mul_lt_mul_of_pos_right hl hm)

/-- An increasing payoff charges only upward increments in
the two-copy covariance formula. -/
theorem forecast_directed_covariance {w v n m e : ℝ} (h : v ≤ w)
    (hn : n-m ≤ e) : (w-v)*(n-m) ≤ (w-v)*e :=
  mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h)

/-- The average on the left controls an upper excursion and
the average on the right controls a lower excursion. -/
theorem forecast_flank_trap {l r n c d e : ℝ}
    (hl : l-c ≤ d) (hr : c-r ≤ d) (hu : n-l ≤ e) (hd : r-n ≤ e) :
    |n-c| ≤ d+e := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A positive centered second moment leaves a positive
conditional variance after the two local averages trap the mean. -/
theorem forecast_flank_variance {v m d b : ℝ} (h : d ≤ v+m)
    (hm : m ≤ b) (hb : 2*b ≤ d) : d/2 ≤ v := by
  linarith

/-- Averaging the positive forecast error under the tilted
starting law suffices for the middle endpoint term. -/
theorem forecast_tilted_bound {mass defect cost eps : ℝ}
    (hm : mass ≤ cost) (he : 0 ≤ eps) (hd : defect ≤ mass*eps) :
    defect ≤ cost*eps :=
  hd.trans (mul_le_mul_of_nonneg_right hm he)

end LSV.Calibration.Comparison.BlowUp
