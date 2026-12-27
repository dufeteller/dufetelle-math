/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A smooth approximation of the absolute value for comparison estimates. -/

open Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

namespace LSV

/-- Smooth approximation of `|x|` that vanishes at the origin. -/
noncomputable def smoothAbsolute (ε x : ℝ) : ℝ := Real.sqrt (x^2 + ε^2) - ε

private theorem abs_le_smoothAbsolute_radius (ε x : ℝ) :
    |x| ≤ Real.sqrt (x^2 + ε^2) := by
  rw [← Real.sqrt_sq_eq_abs x]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Uniform error of the approximation. -/
theorem smoothAbsolute_error (ε x : ℝ) (hε : 0 ≤ ε) :
    |x| - ε ≤ smoothAbsolute ε x ∧ smoothAbsolute ε x ≤ |x| := by
  constructor
  · exact sub_le_sub_right (abs_le_smoothAbsolute_radius ε x) _
  · suffices Real.sqrt (x^2 + ε^2) ≤ |x| + ε by
      exact sub_le_iff_le_add.mpr this
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) hε]⟩

theorem smoothAbsolute_contDiff_order (ε : ℝ) (hε : 0 < ε) (n : WithTop ENat) :
    ContDiff ℝ n (smoothAbsolute ε) := by
  have hp (x : ℝ) : x^2 + ε^2 ≠ 0 := by positivity
  unfold smoothAbsolute
  fun_prop

theorem smoothAbsolute_contDiff (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 2 (smoothAbsolute ε) := smoothAbsolute_contDiff_order ε hε 2

theorem smoothAbsolute_hasDerivAt (ε x : ℝ) (hε : 0 < ε) :
    HasDerivAt (smoothAbsolute ε) (x / Real.sqrt (x^2 + ε^2)) x := by
  have hp : 0 < x^2 + ε^2 := by positivity
  have hd : HasDerivAt (fun y : ℝ => y^2 + ε^2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 x).add_const (ε^2)
  unfold smoothAbsolute
  rw [hasDerivAt_sub_const_iff]
  have he : x / Real.sqrt (x^2 + ε^2) = (2 * x) / (2 * Real.sqrt (x^2 + ε^2)) := by
    field_simp [Real.sqrt_pos.mpr hp |>.ne']
  rw [he]
  exact hd.sqrt hp.ne'

/-- The derivative is bounded by one uniformly in the smoothing parameter. -/
theorem smoothAbsolute_abs_deriv_le_one (ε x : ℝ) (hε : 0 < ε) :
    |deriv (smoothAbsolute ε) x| ≤ 1 := by
  rw [(smoothAbsolute_hasDerivAt ε x hε).deriv, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).2 (abs_le_smoothAbsolute_radius ε x)

/-- Exact curvature of the smooth absolute value. -/
theorem smoothAbsolute_curvature (ε x : ℝ) (hε : 0 < ε) :
    deriv (deriv (smoothAbsolute ε)) x = ε^2 / (Real.sqrt (x^2 + ε^2))^3 := by
  have hp : 0 < x^2 + ε^2 := by positivity
  let r := Real.sqrt (x^2 + ε^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2 = x^2 + ε^2 := Real.sq_sqrt hp.le
  have hdr : HasDerivAt (fun y : ℝ => Real.sqrt (y^2 + ε^2)) (x / r) x := by
    have hd : HasDerivAt (fun y : ℝ => y^2 + ε^2) (2 * x) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 x).add_const (ε^2)
    convert hd.sqrt hp.ne' using 1
    change x / r = (2 * x) / (2 * r)
    field_simp
  have h : HasDerivAt (fun y : ℝ => y / Real.sqrt (y^2 + ε^2))
      ((1 * r - x * (x / r)) / r^2) x :=
    (hasDerivAt_id x).fun_div hdr hr.ne'
  have he : deriv (smoothAbsolute ε) = fun y => y / Real.sqrt (y^2 + ε^2) :=
    funext (fun y => (smoothAbsolute_hasDerivAt ε y hε).deriv)
  rw [he, h.deriv]
  change (1 * r - x * (x / r)) / r^2 = ε^2 / r^3
  field_simp
  linarith only [hr2]

private theorem smoothAbsolute_weighted_curvature (ε x : ℝ) (hε : 0 < ε) :
    0 ≤ (ε^2 / (Real.sqrt (x^2 + ε^2))^3) * |x| ∧
      (ε^2 / (Real.sqrt (x^2 + ε^2))^3) * |x| ≤ 1 := by
  let r := Real.sqrt (x^2 + ε^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = x^2 + ε^2 := Real.sq_sqrt (by positivity)
  refine ⟨by positivity, ?_⟩
  change ε^2 / r^3 * |x| ≤ 1
  rw [div_mul_eq_mul_div, div_le_one (pow_pos hr _), pow_succ]
  have hεr : ε^2 ≤ r^2 := by rw [hr2]; exact le_add_of_nonneg_left (sq_nonneg x)
  exact mul_le_mul hεr (abs_le_smoothAbsolute_radius ε x) (abs_nonneg x) (sq_nonneg r)

private theorem smoothAbsolute_weighted_curvature_tendsto (x : ℝ) :
    Tendsto (fun ε : ℝ => (ε^2 / (Real.sqrt (x^2 + ε^2))^3) * |x|) (𝓝 0) (𝓝 0) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hc : ContinuousAt (fun ε : ℝ => (ε^2 / (Real.sqrt (x^2 + ε^2))^3) * |x|) 0 := by
      have hd : (Real.sqrt (x^2 + (0 : ℝ)^2))^3 ≠ 0 := by
        simpa [Real.sqrt_sq_eq_abs] using pow_ne_zero 3 (abs_ne_zero.mpr hx)
      fun_prop
    simpa using hc.tendsto

/-- The integrated curvature error tends to zero when its variance density
is bounded by the absolute difference times an integrable function. This
uses pointwise convergence, including at a zero difference. -/
theorem smoothAbsolute_integral_curvature_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D Q G : Ω → ℝ)
    (hD : Measurable D) (hQ : Measurable Q) (hG : Integrable G μ)
    (hbound : ∀ᵐ ω ∂μ, 0 ≤ Q ω ∧ Q ω ≤ |D ω| * G ω ∧ 0 ≤ G ω)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, deriv (deriv (smoothAbsolute (ε n))) (D ω) * Q ω ∂μ)
      atTop (𝓝 0) := by
  simp only [smoothAbsolute_curvature _ _ (hε _)]
  have he (ω : Ω) : Tendsto (fun n =>
      (ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 * |D ω|) atTop (𝓝 0) :=
    (smoothAbsolute_weighted_curvature_tendsto (D ω)).comp hlim
  have hle (n : ℕ) {ω : Ω} (hω : 0 ≤ Q ω ∧ Q ω ≤ |D ω| * G ω ∧ 0 ≤ G ω) :
      0 ≤ (ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 * Q ω ∧
      (ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 * Q ω ≤
        ((ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 * |D ω|) * G ω := by
    have hcurv : 0 ≤ (ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 := by positivity
    refine ⟨mul_nonneg hcurv hω.1, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hω.2.1 hcurv
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ)) G
    (F := fun n ω => (ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 * Q ω)
    (fun n => (by fun_prop : Measurable (fun ω =>
      (ε n)^2 / (Real.sqrt ((D ω)^2 + (ε n)^2))^3 * Q ω)).aestronglyMeasurable) hG
    (fun n => hbound.mono (fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hle n hω).1]
      exact (hle n hω).2.trans (mul_le_of_le_one_left hω.2.2
        (smoothAbsolute_weighted_curvature (ε n) (D ω) (hε n)).2))) ?_
  · simpa only [integral_zero] using hconv
  · filter_upwards [hbound] with ω hω
    exact squeeze_zero (fun n => (hle n hω).1) (fun n => (hle n hω).2)
      (by simpa only [zero_mul] using (he ω).mul_const (G ω))

/-- Pass from estimates for the smooth absolute value to the expected
absolute difference. The curvature error uses the same variance density
for each smoothing parameter, as in Itô's formula. -/
theorem integral_abs_le_of_smoothAbsolute_comparison
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure E)
    (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ)
    (D Q G : E → ℝ) (hD : Measurable D) (hQ : Measurable Q) (hG : Integrable G ν)
    (hbound : ∀ᵐ ω ∂ν, 0 ≤ Q ω ∧ Q ω ≤ |D ω| * G ω ∧ 0 ≤ G ω)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hcomparison : ∀ n, (∫ ω, smoothAbsolute (ε n) (X ω) ∂μ) ≤
      (∫ ω, smoothAbsolute (ε n) (Y ω) ∂μ) +
        (∫ w, deriv (deriv (smoothAbsolute (ε n))) (D w) * Q w ∂ν) / 2) :
    (∫ ω, |X ω| ∂μ) ≤ ∫ ω, |Y ω| ∂μ := by
  have ha (V : Ω → ℝ) (hV : Integrable V μ) :
      Tendsto (fun n => ∫ ω, smoothAbsolute (ε n) (V ω) ∂μ)
        atTop (𝓝 (∫ ω, |V ω| ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |V ω|)
    · intro n
      exact ((smoothAbsolute_contDiff (ε n) (hε n)).continuous.comp_aestronglyMeasurable
        hV.aestronglyMeasurable)
    · exact hV.abs
    · intro n
      apply ae_of_all
      intro ω
      have hp : 0 ≤ smoothAbsolute (ε n) (V ω) := by
        apply sub_nonneg.mpr
        exact (Real.le_sqrt (hε n).le (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg _))
      simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using
        (smoothAbsolute_error (ε n) (V ω) (hε n).le).2
    · apply ae_of_all
      intro ω
      have hc : Continuous (fun a : ℝ => smoothAbsolute a (V ω)) := by
        unfold smoothAbsolute
        fun_prop
      simpa [smoothAbsolute, Function.comp_def, Real.sqrt_sq_eq_abs] using (hc.tendsto 0).comp hlim
  have he := smoothAbsolute_integral_curvature_tendsto ν D Q G hD hQ hG hbound ε hε hlim
  apply le_of_tendsto_of_tendsto' (ha X hX)
    (by simpa only [zero_div, add_zero] using (ha Y hY).add (he.div_const 2))
  exact hcomparison

end LSV
