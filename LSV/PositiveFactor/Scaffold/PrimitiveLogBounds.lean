/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PositiveContract

/-! Elementary envelopes. Keep the two rates on each half-line distinct;
these are also the inputs of the periodic conditional-moment estimates. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.HestonPreparation

theorem positive_exp_rpow (z p : ℝ) : (Real.exp z)^p = Real.exp (p*z) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]

theorem positive_one_add_exp_bound (z : ℝ) :
    1+Real.exp z ≤ 2*Real.exp (max z 0) := by
  have h₁ := Real.exp_le_exp.mpr (le_max_left z 0)
  have h₂ : 1 ≤ Real.exp (max z 0) := Real.one_le_exp (le_max_right _ _)
  linarith

theorem positive_one_add_exp_rpow (z p : ℝ) (hp : 0 ≤ p) :
    (1+Real.exp z)^p ≤ Real.exp (p*(Real.log 2+max z 0)) := by
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1+Real.exp z)
    (positive_one_add_exp_bound z) hp
  have he : 2*Real.exp (max z 0) = Real.exp (Real.log 2+max z 0) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [he,positive_exp_rpow] at h
  exact h

theorem positive_min_exp_rpow (z p : ℝ) (hp : 0 ≤ p) :
    min 1 ((Real.exp z)^p) = Real.exp (-p*max (-z) 0) := by
  rw [positive_exp_rpow]
  by_cases hz : 0 ≤ z
  · rw [max_eq_right (by linarith : -z ≤ 0),mul_zero,Real.exp_zero,
      min_eq_left (Real.one_le_exp (mul_nonneg hp hz))]
  · have hz' : z ≤ 0 := le_of_not_ge hz
    rw [max_eq_left (by linarith : 0 ≤ -z),
      min_eq_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp hz'))]
    congr 1
    ring

theorem positive_exp_linear_gaussian (k z e : ℝ) (he : 0 < e) :
    Real.exp (k*|z|) ≤ Real.exp (k^2/(4*e))*Real.exp (e*z^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := linear_gaussian_exponent k |z| e he
  simpa only [sq_abs,add_comm] using h

variable {a : LSV.Heston.LocalVariance} {P : PositiveParameters}

def PositiveInput.logV (F : PositiveInput a P) (w : CoefficientSpace) : ℝ :=
  Real.log (F.normalizedV w.1 (Real.exp w.2.2))

def PositiveParameters.logLower (P : PositiveParameters) : ℝ :=
  max 0 (-Real.log P.cv+P.mMinus*Real.log 2)

def PositiveParameters.logUpper (P : PositiveParameters) : ℝ := max 0 (Real.log (3*P.Cv))

theorem PositiveInput.logV_bounds (F : PositiveInput a P) (t : ℝ) (ht : t ∈ Icc 0 a.T) (x z : ℝ) :
    -P.logLower-P.gamma*max (-z) 0-P.mMinus*max z 0 ≤ F.logV (t,(x,z)) ∧
    F.logV (t,(x,z)) ≤ P.logUpper+P.omega*max (-z) 0+P.mv*max z 0 := by
  let V := F.normalizedV t (Real.exp z)
  let U := P.omega*max (-z) 0+P.mv*max z 0
  let H := P.mMinus*(Real.log 2+max z 0)
  have hV : 0 < V := F.normalizedV_pos t ht _ (Real.exp_pos _)
  have hden : 0 < (1+Real.exp z)^P.mMinus := Real.rpow_pos_of_pos (by positivity) _
  have hmin : 0 < min 1 ((Real.exp z)^P.gamma) := lt_min zero_lt_one (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hL := (F.P3_values t ht _ (Real.exp_pos z)).1
  have hR := (F.P3_values t ht _ (Real.exp_pos z)).2
  change P.cv*min 1 ((Real.exp z)^P.gamma)/(1+Real.exp z)^P.mMinus ≤ V at hL
  change V ≤ P.Cv*(1+(Real.exp z)^P.mv+(Real.exp z)^(-P.omega)) at hR
  have hL' := (div_le_div_of_nonneg_left (mul_nonneg P.cv_pos.le hmin.le) hden
    (positive_one_add_exp_rpow z P.mMinus P.mMinus_nonneg)).trans hL
  change P.cv*min 1 ((Real.exp z)^P.gamma)/Real.exp H ≤ V at hL'
  have hlogL := Real.log_le_log (div_pos (mul_pos P.cv_pos hmin) (Real.exp_pos H)) hL'
  rw [Real.log_div (mul_pos P.cv_pos hmin).ne' (Real.exp_pos H).ne',
    Real.log_mul P.cv_pos.ne' hmin.ne',positive_min_exp_rpow z P.gamma P.gamma_nonneg,
    Real.log_exp,Real.log_exp] at hlogL
  have hU0 : 0 ≤ U := add_nonneg (mul_nonneg P.omega_nonneg (le_max_right _ _))
    (mul_nonneg P.mv_nonneg (le_max_right _ _))
  have h₀ : 1 ≤ Real.exp U := Real.one_le_exp hU0
  have hm : (Real.exp z)^P.mv ≤ Real.exp U := by
    rw [positive_exp_rpow]
    apply Real.exp_le_exp.mpr
    dsimp [U]
    linarith [mul_le_mul_of_nonneg_left (le_max_left z 0) P.mv_nonneg,
      mul_nonneg P.omega_nonneg (le_max_right (-z) 0)]
  have hw : (Real.exp z)^(-P.omega) ≤ Real.exp U := by
    rw [positive_exp_rpow]
    apply Real.exp_le_exp.mpr
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (-z) 0) P.omega_nonneg,
      mul_nonneg P.mv_nonneg (le_max_right z 0)]
  have hR' : V ≤ (3*P.Cv)*Real.exp U := by
    calc
      V ≤ P.Cv*(1+(Real.exp z)^P.mv+(Real.exp z)^(-P.omega)) := hR
      _ ≤ P.Cv*(3*Real.exp U) := mul_le_mul_of_nonneg_left (by linarith) P.Cv_pos.le
      _ = _ := by ring
  have hlogR := Real.log_le_log hV hR'
  rw [Real.log_mul (mul_ne_zero (by norm_num) P.Cv_pos.ne') (Real.exp_pos U).ne',Real.log_exp] at hlogR
  change _ ≤ Real.log V ∧ Real.log V ≤ _
  refine ⟨?_,?_⟩
  · dsimp [H] at hlogL
    unfold PositiveParameters.logLower
    linarith [le_max_right 0 (-Real.log P.cv+P.mMinus*Real.log 2)]
  · dsimp [U] at hlogR
    unfold PositiveParameters.logUpper
    linarith [le_max_right 0 (Real.log (3*P.Cv))]

theorem PositiveInput.logV_subquadratic (F : PositiveInput a P) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 a.T, ∀ x z, |F.logV (t,(x,z))| ≤ C+e*z^2 := by
  let k := P.gamma+P.mMinus+P.omega+P.mv
  let L := P.logLower+P.logUpper
  have hk : 0 ≤ k := by dsimp [k]; linarith [P.gamma_nonneg,P.mMinus_nonneg,P.omega_nonneg,P.mv_nonneg]
  have hL : 0 ≤ L := add_nonneg (le_max_left _ _) (le_max_left _ _)
  refine ⟨L+k^2/(4*e),add_nonneg hL (by positivity),?_⟩
  intro t ht x z
  have hb := F.logV_bounds t ht x z
  have hp : max z 0 ≤ |z| := max_le (le_abs_self z) (abs_nonneg z)
  have hn : max (-z) 0 ≤ |z| := max_le (neg_le_abs z) (abs_nonneg z)
  have hLL : 0 ≤ P.logLower := le_max_left _ _
  have hUU : 0 ≤ P.logUpper := le_max_left _ _
  have hlin : |F.logV (t,(x,z))| ≤ L+k*|z| := by
    apply abs_le.mpr
    dsimp [L,k]
    constructor
    · nlinarith only [hb.1,mul_le_mul_of_nonneg_left hn P.gamma_nonneg,
        mul_le_mul_of_nonneg_left hp P.mMinus_nonneg,hUU,
        mul_nonneg P.omega_nonneg (abs_nonneg z),mul_nonneg P.mv_nonneg (abs_nonneg z)]
    · nlinarith only [hb.2,mul_le_mul_of_nonneg_left hn P.omega_nonneg,
        mul_le_mul_of_nonneg_left hp P.mv_nonneg,hLL,
        mul_nonneg P.gamma_nonneg (abs_nonneg z),mul_nonneg P.mMinus_nonneg (abs_nonneg z)]
  have h := linear_gaussian_exponent k |z| e he
  rw [sq_abs] at h
  linarith

end
end LSV.PositiveFactor.Scaffold
