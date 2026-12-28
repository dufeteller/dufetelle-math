/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Frequency bounds for the normalized terminal smile in the constant-variance model. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The Fourier multiplier furnished by the bridge after the spatial
profile is scaled by the fraction of elapsed maturity. -/
noncomputable def terminalSmileMultiplier (σ T a b ξ : ℝ) : ℝ :=
  ∫ t in a..b, Real.exp (-(σ^2*T*(T-t)*ξ^2/(2*t)))

private theorem intervalIntegrable_terminalSmileKernel
    (σ T ξ : ℝ) {s b : ℝ} (hs : 0 < s) (hsb : s ≤ b) :
    IntervalIntegrable (fun t => Real.exp (-(σ^2*T*(T-t)*ξ^2/(2*t)))) volume s b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hsb ?_
  apply Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
  apply ContinuousOn.neg
  refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => ?_)
  exact (mul_pos (by norm_num) (hs.trans_le ht.1)).ne'

/-- The integrated exponential extends to the window length at zero
frequency and has the explicit rational-exponential value elsewhere. -/
theorem integral_smile_exponential (a L ξ : ℝ) :
    (∫ u in (0:ℝ)..L, Real.exp (-(a*u*ξ^2))) =
      if a*ξ^2 = 0 then L else (1-Real.exp (-(a*L*ξ^2)))/(a*ξ^2) := by
  by_cases h : a*ξ^2 = 0
  · rw [ite_eq_left h]
    simp_rw [show ∀ u : ℝ, -(a*u*ξ^2) = 0 from fun u => by
      rw [show a*u*ξ^2 = (a*ξ^2)*u by ring,h,zero_mul,neg_zero],Real.exp_zero,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  · rw [ite_eq_right h]
    let c := a*ξ^2
    have he : ∀ u : ℝ, Real.exp (-(a*u*ξ^2)) = Real.exp (-(a*ξ^2)*u) := by
      intro u
      congr 1
      ring
    simp_rw [he]
    let F := fun u : ℝ => Real.exp (-c*u)/(-c)
    have hD (u : ℝ) : HasDerivAt F (Real.exp (-c*u)) u := by
      have hLin : HasDerivAt (fun z : ℝ => -c*z) (-c) u := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul (-c)
      have hd := hLin.exp.div_const (-c)
      convert hd using 1
      field_simp [show c ≠ 0 from h]
    change (∫ u in (0:ℝ)..L, Real.exp (-c*u)) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
      ((continuous_const.mul continuous_id).rexp.intervalIntegrable _ _)]
    dsimp only [F]
    rw [mul_zero,Real.exp_zero,div_neg,div_neg]
    ring

/-- The terminal bridge multiplier is squeezed by the two explicit
integrated exponential profiles from the minimal and maximal clock rates. -/
theorem terminalSmileMultiplier_bounds (σ ξ : ℝ) {s T : ℝ}
    (hs : 0 < s) (hST : s ≤ T) :
    (∫ u in (0:ℝ)..(T-s), Real.exp (-((σ^2*T/(2*s))*u*ξ^2))) ≤
      terminalSmileMultiplier σ T s T ξ ∧
    terminalSmileMultiplier σ T s T ξ ≤
      (∫ u in (0:ℝ)..(T-s), Real.exp (-((σ^2/2)*u*ξ^2))) := by
  have hInt := intervalIntegrable_terminalSmileKernel σ T ξ hs hST
  have hChange (a : ℝ) :
      (∫ u in (0:ℝ)..(T-s), Real.exp (-(a*u*ξ^2))) =
        ∫ t in s..T, Real.exp (-(a*(T-t)*ξ^2)) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun u => Real.exp (-(a*u*ξ^2))) T,sub_self]
  have hExp (a : ℝ) : IntervalIntegrable (fun t => Real.exp (-(a*(T-t)*ξ^2))) volume s T :=
    (show Continuous (fun t : ℝ => Real.exp (-(a*(T-t)*ξ^2))) by fun_prop).intervalIntegrable _ _
  have hPosT : 0 < T := hs.trans_le hST
  have hCoef (t : ℝ) (ht : t ∈ Icc s T) :
      σ^2/2 ≤ σ^2*T/(2*t) ∧ σ^2*T/(2*t) ≤ σ^2*T/(2*s) := by
    have hPos : 0 < t := hs.trans_le ht.1
    constructor
    · apply (le_div_iff₀ (show 0 < 2*t by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg σ)]
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left ht.1 (by norm_num))
  have hRewrite (t : ℝ) :
      -(σ^2*T*(T-t)*ξ^2/(2*t)) = -((σ^2*T/(2*t))*(T-t)*ξ^2) := by ring
  unfold terminalSmileMultiplier
  rw [hChange,hChange]
  constructor
  · apply intervalIntegral.integral_mono_on hST (hExp _) hInt
    intro t ht
    rw [hRewrite]
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCoef t ht).2 (sub_nonneg.mpr ht.2)) (sq_nonneg ξ))
  · apply intervalIntegral.integral_mono_on hST hInt (hExp _)
    intro t ht
    rw [hRewrite]
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCoef t ht).1 (sub_nonneg.mpr ht.2)) (sq_nonneg ξ))

/-- The integrated heat profile has two-sided order-two frequency
bounds with explicit constants independent of the frequency. -/
theorem integral_smile_exponential_frequency_bounds {a L : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (ξ : ℝ) :
    L/(1+a*L)/(1+ξ^2) ≤ (∫ u in (0:ℝ)..L, Real.exp (-(a*u*ξ^2))) ∧
      (∫ u in (0:ℝ)..L, Real.exp (-(a*u*ξ^2))) ≤ (L+1/a)/(1+ξ^2) := by
  let I := ∫ u in (0:ℝ)..L, Real.exp (-(a*u*ξ^2))
  have hDen : 0 < 1+a*L := by positivity
  have hFreq : 0 < 1+ξ^2 := by positivity
  have hSpan : I ≤ L := by
    have hInt : IntervalIntegrable (fun u : ℝ => Real.exp (-(a*u*ξ^2))) volume 0 L :=
      (show Continuous (fun u : ℝ => Real.exp (-(a*u*ξ^2))) by fun_prop).intervalIntegrable _ _
    calc
      _ ≤ ∫ _ in (0:ℝ)..L, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on hL hInt intervalIntegrable_const
        intro u hu
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (mul_nonneg ha.le hu.1) (sq_nonneg ξ)))
      _ = L := by simp
  by_cases hξ : ξ = 0
  · subst ξ
    simp only [pow_two,mul_zero,neg_zero,Real.exp_zero,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one,add_zero,div_one]
    exact ⟨div_le_self hL (by linarith only [mul_nonneg ha.le hL]), le_add_of_nonneg_right (by positivity)⟩
  have hc : 0 < a*ξ^2 := mul_pos ha (sq_pos_of_ne_zero hξ)
  have hVal : I = (1-Real.exp (-(a*L*ξ^2)))/(a*ξ^2) := by
    dsimp only [I]
    rw [integral_smile_exponential,ite_eq_right hc.ne']
  have hMass : ξ^2*I ≤ 1/a := by
    rw [hVal,show ξ^2*((1-Real.exp (-(a*L*ξ^2)))/(a*ξ^2)) =
        (1-Real.exp (-(a*L*ξ^2)))/a by field_simp [ha.ne',hξ] ]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) ha.le
  have hLower : L/(1+a*L*ξ^2) ≤ I := by
    let z := (a*ξ^2)*L
    have hz : 0 ≤ z := mul_nonneg hc.le hL
    have hExp : Real.exp (-z) ≤ 1/(1+z) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [Real.add_one_le_exp z])
    have hOne : 0 < 1+z := by positivity
    rw [hVal,show a*L*ξ^2 = z by dsimp only [z]; ring]
    apply (le_div_iff₀ hc).mpr
    calc
      L/(1+z)*(a*ξ^2) = 1-1/(1+z) := by field_simp [hOne.ne']; dsimp only [z]; ring
      _ ≤ 1-Real.exp (-z) := sub_le_sub_left hExp 1
  refine ⟨?_,?_⟩
  · refine (show L/(1+a*L)/(1+ξ^2) ≤ L/(1+a*L*ξ^2) from ?_).trans hLower
    rw [div_div]
    apply div_le_div_of_nonneg_left hL (by positivity)
    nlinarith only [mul_nonneg ha.le hL, sq_nonneg ξ]
  · apply (le_div_iff₀ hFreq).mpr
    nlinarith only [hSpan,hMass]

/-- The full terminal window retains the order-two frequency bounds
needed for the Sobolev comparison. -/
theorem terminalSmileMultiplier_frequency_bounds {σ s T : ℝ}
    (hσ : σ ≠ 0) (hs : 0 < s) (hST : s < T) (ξ : ℝ) :
    (T-s)/(1+(σ^2*T/(2*s))*(T-s))/(1+ξ^2) ≤ terminalSmileMultiplier σ T s T ξ ∧
      terminalSmileMultiplier σ T s T ξ ≤ (T-s+1/(σ^2/2))/(1+ξ^2) := by
  have hσ₂ := sq_pos_of_ne_zero hσ
  have hT := hs.trans hST
  have hL := sub_nonneg.mpr hST.le
  have hb := terminalSmileMultiplier_bounds σ ξ hs hST.le
  exact ⟨(integral_smile_exponential_frequency_bounds (by positivity) hL ξ).1.trans hb.1,
    hb.2.trans (integral_smile_exponential_frequency_bounds (by positivity) hL ξ).2⟩

/-- Reserving the second half of a short terminal window gives the two
exponential bounds on the normalized multiplier at scale `h * ξ²`. -/
theorem terminalSmileMultiplier_half_window_bounds (σ ξ : ℝ) {T h : ℝ}
    (hh : 0 < h) (hT : h ≤ T/2) :
    Real.exp (-(σ^2*T*h*ξ^2/(2*(T-h)))) ≤
      2*terminalSmileMultiplier σ T (T-h) (T-h/2) ξ/h ∧
    2*terminalSmileMultiplier σ T (T-h) (T-h/2) ξ/h ≤ Real.exp (-(σ^2*h*ξ^2/4)) := by
  have hS : 0 < T-h := by linarith only [hh,hT]
  have hPosT : 0 < T := by linarith only [hh,hT]
  have hSB : T-h ≤ T-h/2 := by linarith only [hh]
  have hInt := intervalIntegrable_terminalSmileKernel σ T ξ hS hSB
  let K := fun t : ℝ => Real.exp (-(σ^2*T*(T-t)*ξ^2/(2*t)))
  let low := Real.exp (-(σ^2*T*h*ξ^2/(2*(T-h))))
  let high := Real.exp (-(σ^2*h*ξ^2/4))
  have hBounds (t : ℝ) (ht : t ∈ Icc (T-h) (T-h/2)) :
      low ≤ K t ∧ K t ≤ high := by
    have ht₀ := hS.trans_le ht.1
    have hLeft : h/4 ≤ T*(T-t)/(2*t) := by
      apply (le_div_iff₀ (show 0 < 2*t by positivity)).mpr
      have h₁ := mul_le_mul_of_nonneg_left (show t ≤ T by linarith only [ht.2,hh]) hh.le
      have h₂ := mul_le_mul_of_nonneg_left (show h/2 ≤ T-t by linarith only [ht.2]) hPosT.le
      nlinarith only [h₁,h₂]
    have hRight : T*(T-t)/(2*t) ≤ T*h/(2*(T-h)) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith only [ht.1]) hPosT.le) (by positivity)
        (mul_le_mul_of_nonneg_left ht.1 (by norm_num))
    have hScale : 0 ≤ σ^2*ξ^2 := by positivity
    have hA := mul_le_mul_of_nonneg_left hRight hScale
    have hB := mul_le_mul_of_nonneg_left hLeft hScale
    have he (u v : ℝ) :
        σ^2*ξ^2*(T*u/(2*v)) = σ^2*T*u*ξ^2/(2*v) := by ring
    rw [he,he] at hA
    rw [he,show σ^2*ξ^2*(h/4) = σ^2*h*ξ^2/4 by ring] at hB
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg hA),Real.exp_le_exp.mpr (neg_le_neg hB)⟩
  have hLo := intervalIntegral.integral_mono_on hSB (intervalIntegrable_const (c := low)) hInt
    (fun t ht => (hBounds t ht).1)
  have hHi := intervalIntegral.integral_mono_on hSB hInt (intervalIntegrable_const (c := high))
    (fun t ht => (hBounds t ht).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hLo hHi
  change low ≤ 2*(∫ t in (T-h)..(T-h/2), K t)/h ∧
    2*(∫ t in (T-h)..(T-h/2), K t)/h ≤ high
  exact ⟨(le_div_iff₀ hh).mpr (by linarith only [hLo]),
    (div_le_iff₀ hh).mpr (by linarith only [hHi])⟩

end DufetelleMath.MathematicalFinance
