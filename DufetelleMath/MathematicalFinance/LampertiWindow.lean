/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SpotSmileProfileBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The local Lamperti coordinate for a physical variance profile. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The window coordinate normalizes the diffusion coefficient by the
positive square root of the relative physical variance. -/
noncomputable def lampertiWindowCoordinate (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..x, (1+f z)^(-1/2:ℝ)

theorem hasDerivAt_lampertiWindowCoordinate (f : ℝ → ℝ) (hF : Continuous f)
    (hPos : ∀ x, 0 < 1+f x) (x : ℝ) :
    HasDerivAt (lampertiWindowCoordinate f) ((1+f x)^(-1/2:ℝ)) x := by
  have hc : Continuous (fun z => (1+f z)^(-1/2:ℝ)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hc₁ : ContinuousAt (fun u : ℝ => 1+f u) z := hF.continuousAt.const_add 1
    exact hc₁.rpow_const (Or.inl (hPos z).ne')
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The transformed drift relative to the reference log return is
the difference of the root term and the Lamperti curvature correction. -/
theorem lampertiWindowCoordinate_generator (f f' : ℝ → ℝ)
    (hF : Continuous f) (hD : ∀ x, HasDerivAt f (f' x) x)
    (hPos : ∀ x, 0 < 1+f x) (x Y : ℝ) :
    Y*(1+f x)/2*(deriv (deriv (lampertiWindowCoordinate f)) x-
      deriv (lampertiWindowCoordinate f) x)+Y/2 =
      Y*((1-Real.sqrt (1+f x))/2-f' x/(4*Real.sqrt (1+f x))) := by
  have hDer : deriv (lampertiWindowCoordinate f) = fun z => (1+f z)^(-1/2:ℝ) :=
    funext fun z => (hasDerivAt_lampertiWindowCoordinate f hF hPos z).deriv
  have h := (Real.hasDerivAt_rpow_const (p := (-1/2:ℝ)) (Or.inl (hPos x).ne')).comp x
    ((hD x).const_add 1)
  have h' : HasDerivAt (fun z => (1+f z)^(-1/2:ℝ))
      ((-1/2:ℝ)*(1+f x)^((-1/2:ℝ)-1)*f' x) x := h
  rw [hDer,h'.deriv]
  let a := 1+f x
  have ha : 0 < a := hPos x
  have h₁ : a*a^(-1/2:ℝ) = Real.sqrt a := by
    conv_lhs => lhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha,show (1:ℝ)+(-1/2) = 1/2 by norm_num,Real.sqrt_eq_rpow]
  have h₂ : a*a^((-1/2:ℝ)-1) = (Real.sqrt a)⁻¹ := by
    conv_lhs => lhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha,show (1:ℝ)+(-1/2-1) = -(1/2) by norm_num,
      Real.rpow_neg ha.le,Real.sqrt_eq_rpow]
  change Y*a/2*((-1/2:ℝ)*a^((-1/2:ℝ)-1)*f' x-a^(-1/2:ℝ))+Y/2 =
    Y*((1-Real.sqrt a)/2-f' x/(4*Real.sqrt a))
  have he : Y*a/2*((-1/2:ℝ)*a^((-1/2:ℝ)-1)*f' x-a^(-1/2:ℝ))+Y/2 =
      Y/2-(Y/2)*(a*a^(-1/2:ℝ))-(Y*f' x/4)*(a*a^((-1/2:ℝ)-1)) := by ring
  rw [he,h₁,h₂]
  ring

/-- The window-space mean-value identity recovers the log increment
as a root volatility times the Lamperti increment. -/
theorem exists_lampertiWindow_increment_factor (f : ℝ → ℝ) (hF : Continuous f)
    (hPos : ∀ x, 0 < 1+f x) (x y : ℝ) :
    ∃ z, y-x = Real.sqrt (1+f z)*(lampertiWindowCoordinate f y-lampertiWindowCoordinate f x) := by
  have hc : Continuous (lampertiWindowCoordinate f) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_lampertiWindowCoordinate f hF hPos u).continuousAt
  have hStep (a b : ℝ) (hab : a < b) :
      ∃ z, b-a = Real.sqrt (1+f z)*(lampertiWindowCoordinate f b-lampertiWindowCoordinate f a) := by
    obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope (lampertiWindowCoordinate f)
      (fun z => (1+f z)^(-1/2:ℝ)) hab hc.continuousOn
      (fun z _ => hasDerivAt_lampertiWindowCoordinate f hF hPos z)
    refine ⟨z,?_⟩
    have hS : 0 < Real.sqrt (1+f z) := Real.sqrt_pos.mpr (hPos z)
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (hPos z).le,
      ← Real.sqrt_eq_rpow,← one_div] at hz
    have he := (div_eq_div_iff hS.ne' (sub_ne_zero.mpr hab.ne')).mp hz
    linarith only [he]
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact hStep _ _ hxy
  · subst y
    exact ⟨x,by simp⟩
  · obtain ⟨z,hz⟩ := hStep _ _ hyx
    exact ⟨z,by linarith only [hz]⟩

/-- A Lamperti increment budget converts to a log increment budget
uniformly in the entry point of the perturbed path. -/
theorem abs_lampertiWindow_log_increment_error_le
    (f : ℝ → ℝ) (hF : Continuous f) {r A b C J Z x y : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hb : b = 1-A*r) (hb₀ : 0 < b)
    (hf : ∀ z, |f z| ≤ A*r)
    (hWindow : |lampertiWindowCoordinate f y-lampertiWindowCoordinate f x-Z| ≤ r*C*J) :
    |y-x-Z| ≤ r*(A*|Z|/(1+Real.sqrt b)+Real.sqrt (1+A*r)*C*J) := by
  have hLow (z : ℝ) : b ≤ 1+f z := by linarith only [hb,(abs_le.mp (hf z)).1]
  obtain ⟨z,hz⟩ := exists_lampertiWindow_increment_factor f hF
    (fun z => hb₀.trans_le (hLow z)) x y
  let R := Real.sqrt (1+f z)
  let e := lampertiWindowCoordinate f y-lampertiWindowCoordinate f x-Z
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR' : R ≤ Real.sqrt (1+A*r) := Real.sqrt_le_sqrt (by linarith only [(abs_le.mp (hf z)).2])
  have hStep : |R-1| ≤ A*r/(1+Real.sqrt b) :=
    (abs_sqrt_one_add_sub_one_le hb₀.le (hLow z)).trans (div_le_div_of_nonneg_right (hf z) (by positivity))
  change y-x = R*(lampertiWindowCoordinate f y-lampertiWindowCoordinate f x) at hz
  have hEq : y-x-Z = (R-1)*Z+R*e := by rw [hz]; dsimp only [e]; ring
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hR]
  refine (add_le_add (mul_le_mul_of_nonneg_right hStep (abs_nonneg Z))
    (mul_le_mul hR' hWindow (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

/-- The window's Lamperti drift correction is bounded by the integrated
factor times a constant depending only on the chosen profile radius. -/
theorem abs_integral_lampertiWindow_drift_error_le
    (f f' X Y : ℝ → ℝ) {a b r A S B : ℝ}
    (hab : a ≤ b) (hr : 0 ≤ r) (hS : 0 ≤ S) (hB₀ : 0 < B)
    (hB : B = 1-A*r) (hF : ∀ z, |f z| ≤ A*r) (hF' : ∀ z, |f' z| ≤ S*r)
    (hY : ∀ t ∈ Icc a b, 0 ≤ Y t) (hYI : IntervalIntegrable Y volume a b)
    (hInt : IntervalIntegrable (fun t =>
      ((1-Real.sqrt (1+f (X t)))/2-f' (X t)/(4*Real.sqrt (1+f (X t))))*Y t) volume a b) :
    |∫ t in a..b, ((1-Real.sqrt (1+f (X t)))/2-f' (X t)/(4*Real.sqrt (1+f (X t))))*Y t| ≤
      r*(A/(2*(1+Real.sqrt B))+S/(4*Real.sqrt B))*(∫ t in a..b,Y t) := by
  let c := r*(A/(2*(1+Real.sqrt B))+S/(4*Real.sqrt B))
  have hPos (z : ℝ) : B ≤ 1+f z := by linarith only [hB,(abs_le.mp (hF z)).1]
  have hOne (z : ℝ) : |(1-Real.sqrt (1+f z))/2-f' z/(4*Real.sqrt (1+f z))| ≤ c := by
    refine (abs_sub _ _).trans ?_
    have h₁ : |Real.sqrt (1+f z)-1| ≤ A*r/(1+Real.sqrt B) :=
      (abs_sqrt_one_add_sub_one_le hB₀.le (hPos z)).trans (div_le_div_of_nonneg_right (hF z) (by positivity))
    have h₁' : |(1-Real.sqrt (1+f z))/2| ≤ A*r/(1+Real.sqrt B)/2 := by
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_sub_comm]
      exact div_le_div_of_nonneg_right h₁ (by norm_num)
    have h₂ : |f' z/(4*Real.sqrt (1+f z))| ≤ S*r/(4*Real.sqrt B) := by
      have hRoot : 0 < Real.sqrt (1+f z) := Real.sqrt_pos.mpr (hB₀.trans_le (hPos z))
      rw [abs_div,abs_of_pos (mul_pos (by norm_num) hRoot)]
      exact div_le_div₀ (by positivity) (hF' z) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hPos z)) (by norm_num))
    refine (add_le_add h₁' h₂).trans_eq ?_
    dsimp only [c]
    have hRoot : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB₀
    field_simp [hRoot.ne', show 1+Real.sqrt B ≠ 0 by positivity]
  calc
    _ ≤ ∫ t in a..b, ‖((1-Real.sqrt (1+f (X t)))/2-f' (X t)/(4*Real.sqrt (1+f (X t))))*Y t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, c*Y t := by
      apply intervalIntegral.integral_mono_on hab hInt.norm (hYI.const_mul c)
      intro t ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hY t ht)]
      exact mul_le_mul_of_nonneg_right (hOne (X t)) (hY t ht)
    _ = _ := intervalIntegral.integral_const_mul c Y

/-- Once the Lamperti drift identity holds on a window, the difference
between the actual and reference log increments has the prescribed pathwise budget. -/
theorem abs_lampertiWindow_log_change_le_of_drift_identity
    (f f' X Y : ℝ → ℝ) {a b r A S B Z : ℝ}
    (hab : a ≤ b) (hr : 0 ≤ r) (hA : 0 ≤ A) (hS : 0 ≤ S) (hB₀ : 0 < B)
    (hB : B = 1-A*r) (hFC : Continuous f)
    (hF : ∀ z, |f z| ≤ A*r) (hF' : ∀ z, |f' z| ≤ S*r)
    (hY : ∀ t ∈ Icc a b, 0 ≤ Y t) (hYI : IntervalIntegrable Y volume a b)
    (hInt : IntervalIntegrable (fun t =>
      ((1-Real.sqrt (1+f (X t)))/2-f' (X t)/(4*Real.sqrt (1+f (X t))))*Y t) volume a b)
    (hWindow : lampertiWindowCoordinate f (X b)-lampertiWindowCoordinate f (X a)-Z =
      ∫ t in a..b, ((1-Real.sqrt (1+f (X t)))/2-f' (X t)/(4*Real.sqrt (1+f (X t))))*Y t) :
    |X b-X a-Z| ≤ r*(A*|Z|/(1+Real.sqrt B)+Real.sqrt (1+A*r)*
      (A/(2*(1+Real.sqrt B))+S/(4*Real.sqrt B))*(∫ t in a..b,Y t)) := by
  apply abs_lampertiWindow_log_increment_error_le f hFC hr hA hB hB₀ hF
  rw [hWindow]
  exact abs_integral_lampertiWindow_drift_error_le f f' X Y hab hr hS hB₀ hB hF hF' hY hYI hInt

private theorem sq_linear_trig_le (u v x : ℝ) :
    (u*Real.cos x+v*Real.sin x)^2 ≤ u^2+v^2 := by
  have he : (u*Real.cos x+v*Real.sin x)^2+(u*Real.sin x-v*Real.cos x)^2 = u^2+v^2 := by
    linear_combination (u^2+v^2)*Real.sin_sq_add_cos_sq x
  linarith only [he, sq_nonneg (u*Real.sin x-v*Real.cos x)]

/-- The fourth Fourier mode has the sharp uniform first-derivative
bound used in the window and the rotated profile-plus-derivative bound. -/
theorem fourthMode_lampertiWindow_bounds {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (x : ℝ) :
    |deriv (spotSmileTrigProfile 4 u v) x| ≤ 4*Real.sqrt 2*r ∧
      |spotSmileTrigProfile 4 u v x+deriv (spotSmileTrigProfile 4 u v) x| ≤ 6*r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hu
  have hu₂ : u^2 ≤ r^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv₂ : v^2 ≤ r^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h₀ : |v*Real.cos (4*x)+(-u)*Real.sin (4*x)| ≤ Real.sqrt 2*r := by
    have hh := Real.abs_le_sqrt (sq_linear_trig_le v (-u) (4*x))
    refine hh.trans ?_
    have he : Real.sqrt (2*r^2) = Real.sqrt 2*r := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq hr]
    rw [← he]
    exact Real.sqrt_le_sqrt (by nlinarith only [hu₂,hv₂])
  rw [(spotSmileTrigProfile_hasDerivAt 4 u v x).deriv]
  constructor
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    rw [add_comm]
    linarith only [h₀]
  · have he : spotSmileTrigProfile 4 u v x+
        4*(-u*Real.sin (4*x)+v*Real.cos (4*x)) =
        (u+4*v)*Real.cos (4*x)+(v-4*u)*Real.sin (4*x) := by
      unfold spotSmileTrigProfile
      ring
    rw [he]
    refine (Real.abs_le_sqrt (sq_linear_trig_le (u+4*v) (v-4*u) (4*x))).trans ?_
    rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hr)]
    apply Real.sqrt_le_sqrt
    nlinarith only [hu₂,hv₂,sq_nonneg r]

/-- Summing the local bounds over the active windows yields the log-return
envelope when inactive increments cancel. -/
theorem sum_lampertiWindow_log_increment_error_le {ι : Type*}
    (windows : Finset ι) (perturbed reference integratedVariance : ι → ℝ)
    {r A S b : ℝ}
    (hLocal : ∀ j ∈ windows, |perturbed j-reference j| ≤
      r*(A*|reference j|/(1+Real.sqrt b)+Real.sqrt (1+A*r)*
        (A/(2*(1+Real.sqrt b))+S/(4*Real.sqrt b))*integratedVariance j)) :
    |(∑ j ∈ windows, perturbed j)-(∑ j ∈ windows, reference j)| ≤
      r*(∑ j ∈ windows, (A*|reference j|/(1+Real.sqrt b)+Real.sqrt (1+A*r)*
        (A/(2*(1+Real.sqrt b))+S/(4*Real.sqrt b))*integratedVariance j)) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hLocal)

end DufetelleMath.MathematicalFinance
