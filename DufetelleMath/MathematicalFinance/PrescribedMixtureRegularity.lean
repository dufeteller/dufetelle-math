/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.QuadraticLogisticBounds
import DufetelleMath.MathematicalFinance.PrescribedLognormalMixture
import DufetelleMath.MathematicalFinance.PublishedSquaredReturnCalendar

/-! Uniform spatial derivatives of the prescribed local variance in §26. -/

open Set

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- Constant term of the log odds of the two Gaussian components. -/
def prescribedMixtureLogOddsConstant (A B : ℝ) : ℝ := Real.log (B/A)/2+(B-A)/8

/-- Coefficient of the squared centered price in the log odds. -/
def prescribedMixtureLogOddsQuadratic (A B : ℝ) : ℝ := 1/(2*B)-1/(2*A)

/-- The local variance equals the lower component level plus the level
spread times the logistic posterior weight. -/
theorem prescribedLognormalMixtureVariance_eq_logistic (x₀ a b x : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    prescribedLognormalMixtureVariance x₀ A B a b x = b + (a-b)*
      quadraticLogisticWeight (prescribedMixtureLogOddsConstant A B)
        (prescribedMixtureLogOddsQuadratic A B) (x-x₀) := by
  have hpos (L : ℝ) (hL : 0 < L) : 0 < prescribedLognormalDensity x₀ L x :=
    ProbabilityTheory.gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hL).ne'
  let p := prescribedLognormalDensity x₀ A x
  let q := prescribedLognormalDensity x₀ B x
  have hn : p + q ≠ 0 := (add_pos (hpos A hA) (hpos B hB)).ne'
  have hh : quadraticLogisticWeight (prescribedMixtureLogOddsConstant A B)
      (prescribedMixtureLogOddsQuadratic A B) (x-x₀) = p/(p+q) :=
    (prescribedLognormalMixture_weight_eq_logistic x₀ x hA hB).symm
  rw [hh]
  change (a*p+b*q)/(p+q) = _
  field_simp
  ring

private theorem differentiable_deriv_quadraticLogisticWeight (a b : ℝ) :
    Differentiable ℝ (deriv (quadraticLogisticWeight a b)) := by
  have he : deriv (quadraticLogisticWeight a b) =
      fun x => 2*b*x*Real.exp (-(a+b*x^2))*(quadraticLogisticWeight a b x)^2 :=
    funext (fun x => (quadraticLogisticWeight_hasDerivAt a b x).deriv)
  rw [he]
  have hp : Differentiable ℝ (quadraticLogisticWeight a b) :=
    fun x => (quadraticLogisticWeight_hasDerivAt a b x).differentiableAt
  fun_prop

/-- Bounds for both spatial derivatives on the whole price line. The
ordering of total variances gives the nonnegative quadratic coefficient
needed for decay in the price tails. -/
theorem prescribedLognormalMixtureVariance_deriv_bounds (x₀ a b x : ℝ) {A B : ℝ}
    (hB : 0 < B) (hBA : B ≤ A) :
    let w := prescribedLognormalMixtureVariance x₀ A B a b
    let d := prescribedMixtureLogOddsConstant A B
    let c := prescribedMixtureLogOddsQuadratic A B
    |deriv w x| ≤ |a-b| * (4*Real.sqrt c*Real.exp (-d)) ∧
      |deriv (deriv w) x| ≤ |a-b| * (14*c*Real.exp (-d)) := by
  intro w d c
  have hA := hB.trans_le hBA
  have hc : 0 ≤ c := sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hBA zero_le_two))
  let f := quadraticLogisticWeight d c
  have he : w = fun y => b + (a-b)*f (y-x₀) :=
    funext (fun y => prescribedLognormalMixtureVariance_eq_logistic x₀ a b y hA hB)
  have hf : Differentiable ℝ f := fun y => (quadraticLogisticWeight_hasDerivAt d c y).differentiableAt
  have h₁ : deriv w = fun y => (a-b)*deriv f (y-x₀) := by
    rw [he]
    funext y
    have h := (((hf (y-x₀)).hasDerivAt.comp y ((hasDerivAt_id y).sub_const x₀)).const_mul (a-b)).const_add b
    simpa only [mul_one,Function.comp_apply,id_eq] using h.deriv
  have hf₂ : Differentiable ℝ (deriv f) := differentiable_deriv_quadraticLogisticWeight d c
  have h₂ : deriv (deriv w) x = (a-b)*deriv (deriv f) (x-x₀) := by
    rw [h₁]
    have h := (((hf₂ (x-x₀)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const x₀)).const_mul (a-b))
    simpa only [mul_one,Function.comp_apply,id_eq] using h.deriv
  constructor
  · rw [h₁,show (fun y => (a-b)*deriv f (y-x₀)) x = (a-b)*deriv f (x-x₀) from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_deriv_quadraticLogisticWeight_le d c (x-x₀) hc) (abs_nonneg _)
  · rw [h₂,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_deriv_two_quadraticLogisticWeight_le d c (x-x₀) hc) (abs_nonneg _)

/-- Fixed positive bounds on the accumulated variances give spatial
derivative bounds independent of the two variances and the log price. -/
theorem prescribedLognormalMixtureVariance_uniform_deriv_bounds (x₀ a b x : ℝ)
    {A B l u : ℝ} (hl : 0 < l) (hB : l ≤ B) (hBA : B ≤ A) (hA : A ≤ u) :
    let w := prescribedLognormalMixtureVariance x₀ A B a b
    let d₀ := Real.log (l/u)/2+(l-u)/8
    let c₀ := 1/(2*l)
    |deriv w x| ≤ |a-b| * (4*Real.sqrt c₀*Real.exp (-d₀)) ∧
      |deriv (deriv w) x| ≤ |a-b| * (14*c₀*Real.exp (-d₀)) := by
  intro w d₀ c₀
  let c := prescribedMixtureLogOddsQuadratic A B
  let d := prescribedMixtureLogOddsConstant A B
  have hpB : 0 < B := hl.trans_le hB
  have hpA : 0 < A := hpB.trans_le hBA
  have hpu : 0 < u := hpA.trans_le hA
  have hc : 0 ≤ c := sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hBA zero_le_two))
  have hc₀ : c ≤ c₀ := by
    change 1/(2*B)-1/(2*A) ≤ 1/(2*l)
    have h := one_div_le_one_div_of_le (show 0 < 2*l by positivity)
      (mul_le_mul_of_nonneg_left hB zero_le_two)
    exact (sub_le_self _ (by positivity)).trans h
  have hd₀ : d₀ ≤ d := by
    change Real.log (l/u)/2+(l-u)/8 ≤ Real.log (B/A)/2+(B-A)/8
    have hr : l/u ≤ B/A := by
      refine (div_le_div_of_nonneg_right hB hpu.le).trans ?_
      exact div_le_div_of_nonneg_left hpB.le hpA hA
    have hlog := Real.log_le_log (div_pos hl hpu) hr
    linarith only [hlog,hB,hA]
  have he := Real.exp_le_exp.mpr (neg_le_neg hd₀)
  obtain ⟨h₁,h₂⟩ := prescribedLognormalMixtureVariance_deriv_bounds x₀ a b x hpB hBA
  refine ⟨h₁.trans ?_,h₂.trans ?_⟩
  · gcongr
  · gcongr

set_option maxRecDepth 12000 in
/-- One ellipticity interval covers the three markets and their three
fixing blocks, using the levels and spreads of the published calendar. -/
theorem publishedLognormalMixtureVariance_mem_ellipticity (x₀ x : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (market block : Fin 3) :
    let daily := (publishedSquaredReturnCalendar 0 market block).daily
    let c : ℝ := 252*(daily.meanVariance : ℝ)
    let d : ℝ := daily.localSpread
    prescribedLognormalMixtureVariance x₀ A B (c*(1+d)) (c*(1-d)) x ∈
      Icc ((9/250 : ℝ)*(189/200)) ((11/250 : ℝ)*(211/200)) := by
  intro daily c d
  have hc₀ : (9/250 : ℚ) ≤ 252*daily.meanVariance := by
    fin_cases market <;> fin_cases block <;> decide +kernel
  have hc₁ : 252*daily.meanVariance ≤ (11/250 : ℚ) := by
    fin_cases market <;> fin_cases block <;> decide +kernel
  have hd₀ : 0 ≤ daily.localSpread := by fin_cases market <;> fin_cases block <;> decide +kernel
  have hd₁ : daily.localSpread ≤ (11/200 : ℚ) := by
    fin_cases market <;> fin_cases block <;> decide +kernel
  have hc : (9/250 : ℝ) ≤ c := by
    have h : ((9/250 : ℚ) : ℝ) ≤ ((252*daily.meanVariance : ℚ) : ℝ) := Rat.cast_le.mpr hc₀
    push_cast at h
    exact h
  have hc' : c ≤ (11/250 : ℝ) := by
    have h : ((252*daily.meanVariance : ℚ) : ℝ) ≤ ((11/250 : ℚ) : ℝ) := Rat.cast_le.mpr hc₁
    push_cast at h
    exact h
  have hd : 0 ≤ d := by change 0 ≤ (daily.localSpread : ℝ); exact_mod_cast hd₀
  have hd' : d ≤ (11/200 : ℝ) := by
    have h : (daily.localSpread : ℝ) ≤ ((11/200 : ℚ) : ℝ) := Rat.cast_le.mpr hd₁
    push_cast at h
    exact h
  have hcPos : 0 ≤ c := (by norm_num : (0:ℝ) ≤ 9/250).trans hc
  have hv := prescribedLognormalMixtureVariance_mem_Icc x₀ (c*(1+d)) (c*(1-d)) x hA hB
    (mul_le_mul_of_nonneg_left (by linarith) hcPos)
  exact ⟨(mul_le_mul hc (by linarith) (by norm_num) hcPos).trans hv.1,
    hv.2.trans (mul_le_mul hc' (by linarith) (by linarith) (by norm_num))⟩

end
end DufetelleMath.MathematicalFinance
