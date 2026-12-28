/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Pointwise and first-price-derivative bounds for the recalibrated multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- Relative moments near one give uniform positivity of the quotient
and linear displacement bounds for the quotient and its square root. -/
theorem cirRelativeScalarMultiplier_bounds {h p m ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/4)
    (hh : |h| ≤ ε) (hp : |p| ≤ ε) (hm : |m| ≤ ε) :
    let R := (1+h)*(1+p)/(1+m)
    9/20 ≤ R ∧ R ≤ 25/12 ∧ |R-1| ≤ 5*ε ∧ |Real.sqrt R-1| ≤ 5*ε := by
  intro R
  have h₀ : (3/4 : ℝ) ≤ 1+h := by linarith [(abs_le.mp hh).1]
  have p₀ : (3/4 : ℝ) ≤ 1+p := by linarith [(abs_le.mp hp).1]
  have m₀ : (3/4 : ℝ) ≤ 1+m := by linarith [(abs_le.mp hm).1]
  have h₁ : 1+h ≤ 5/4 := by linarith [(abs_le.mp hh).2]
  have p₁ : 1+p ≤ 5/4 := by linarith [(abs_le.mp hp).2]
  have m₁ : 1+m ≤ 5/4 := by linarith [(abs_le.mp hm).2]
  have hmpos : 0 < 1+m := by linarith
  have hLower : 9/20 ≤ R := by
    apply (le_div_iff₀ hmpos).mpr
    exact (mul_le_mul_of_nonneg_left m₁ (by norm_num : (0 : ℝ) ≤ 9/20)).trans
      ((by norm_num : (9/20 : ℝ)*(5/4) = (3/4)*(3/4)) ▸
        mul_le_mul h₀ p₀ (by norm_num) (by linarith))
  have hUpper : R ≤ 25/12 := by
    apply (div_le_iff₀ hmpos).mpr
    calc
      _ ≤ (5/4 : ℝ)*(5/4) := mul_le_mul h₁ p₁ (by linarith) (by norm_num)
      _ = (25/12 : ℝ)*(3/4) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left m₀ (by norm_num)
  have hR : |R-1| ≤ 5*ε := by
    have he : R-1 = (h+p+h*p-m)/(1+m) := by dsimp only [R]; field_simp [hmpos.ne']; ring
    rw [he,abs_div,abs_of_pos hmpos]
    apply (div_le_iff₀ hmpos).mpr
    have hprod : |h*p| ≤ ε^2 := by rw [abs_mul,sq]; exact mul_le_mul hh hp (abs_nonneg _) hε
    calc
      _ ≤ (|h|+|p|)+|h*p|+|m| := (abs_sub _ _).trans (add_le_add
        ((abs_add_le (h+p) (h*p)).trans (add_le_add (abs_add_le h p) le_rfl)) le_rfl)
      _ ≤ ε+ε+ε^2+ε := add_le_add (add_le_add (add_le_add hh hp) hprod) hm
      _ ≤ 5*ε*(1+m) := by
        have hs := mul_le_mul_of_nonneg_right hsmall hε
        have hmin := mul_le_mul_of_nonneg_left m₀ (show 0 ≤ 5*ε by positivity)
        nlinarith only [hs,hmin,hε]
  refine ⟨hLower,hUpper,hR,?_⟩
  have hden : 1 ≤ Real.sqrt R+1 := by linarith [Real.sqrt_nonneg R]
  have he : (Real.sqrt R-1)*(Real.sqrt R+1) = R-1 := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ R by linarith)]
  have he' : |Real.sqrt R-1| * (Real.sqrt R+1) = |R-1| := by
    rw [← he,abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.sqrt R+1)]
  exact ((le_mul_of_one_le_right (abs_nonneg _) hden).trans_eq he').trans hR

/-- The first price derivative of the positive recalibration quotient and
of its square root retain a common small-slope budget. -/
theorem cirRelativeScalarMultiplier_deriv_le {h p m : ℝ → ℝ} {x h' p' m' ε δ : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/4) (hδ : 0 ≤ δ)
    (hh : |h x| ≤ ε) (hp : |p x| ≤ ε) (hm : |m x| ≤ ε)
    (dh : HasDerivAt h h' x) (dp : HasDerivAt p p' x) (dm : HasDerivAt m m' x)
    (hh' : |h'| ≤ δ) (hp' : |p'| ≤ δ) (hm' : |m'| ≤ δ) :
    let R (t : ℝ) := (1+h t)*(1+p t)/(1+m t)
    |deriv R x| ≤ 7*δ ∧ |deriv (fun t => Real.sqrt (R t)) x| ≤ 7*δ := by
  intro R
  have hr := cirRelativeScalarMultiplier_bounds hε hsmall hh hp hm
  change 9/20 ≤ R x ∧ _ at hr
  have h₀ : (3/4 : ℝ) ≤ 1+h x := by linarith [(abs_le.mp hh).1]
  have p₀ : (3/4 : ℝ) ≤ 1+p x := by linarith [(abs_le.mp hp).1]
  have m₀ : (3/4 : ℝ) ≤ 1+m x := by linarith [(abs_le.mp hm).1]
  have h₁ : 1+h x ≤ 5/4 := by linarith [(abs_le.mp hh).2]
  have p₁ : 1+p x ≤ 5/4 := by linarith [(abs_le.mp hp).2]
  have hmpos : 0 < 1+m x := by linarith
  have hmne := hmpos.ne'
  have hhD : HasDerivAt (fun t => 1+h t) h' x := dh.const_add 1
  have hpD : HasDerivAt (fun t => 1+p t) p' x := dp.const_add 1
  have hmD : HasDerivAt (fun t => 1+m t) m' x := dm.const_add 1
  have hD₁ := hhD.fun_mul hpD
  have hD := hD₁.div hmD hmne
  have hE : deriv R x = (h'*(1+p x)+(1+h x)*p')/(1+m x)-(R x)*m'/(1+m x) := by
    rw [show deriv R x = _ from hD.deriv]
    dsimp only [R]
    field_simp [hmne]
  have hn : |h'*(1+p x)+(1+h x)*p'| ≤ (5/2)*δ := by
    calc
      _ ≤ |h'*(1+p x)|+|(1+h x)*p'| := abs_add_le _ _
      _ ≤ δ*(5/4)+(5/4)*δ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 1+p x by linarith),
          abs_of_nonneg (show 0 ≤ 1+h x by linarith)]
        exact add_le_add (mul_le_mul hh' p₁ (by linarith) hδ) (mul_le_mul h₁ hp' (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hn' : |R x*m'| ≤ (25/12)*δ := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ R x by linarith only [hr.1])]
    exact mul_le_mul hr.2.1 hm' (abs_nonneg _) (by norm_num)
  have hb : |deriv R x| ≤ 7*δ := by
    rw [hE]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_of_pos hmpos,← add_div]
    apply (div_le_iff₀ hmpos).mpr
    have ht := mul_le_mul_of_nonneg_left m₀ (show 0 ≤ 7*δ by positivity)
    linarith only [add_le_add hn hn',ht,hδ]
  refine ⟨hb,?_⟩
  have hpos : 0 < R x := by linarith only [hr.1]
  have hD₂ : HasDerivAt R (deriv R x) x := hD.differentiableAt.hasDerivAt
  rw [(hD₂.sqrt hpos.ne').deriv,abs_div,abs_of_pos (show 0 < 2*Real.sqrt (R x) by positivity)]
  have hd : 1 ≤ 2*Real.sqrt (R x) := by
    have h := Real.sq_sqrt hpos.le
    nlinarith only [h,hr.1,Real.sqrt_nonneg (R x),sq_nonneg (Real.sqrt (R x)-1/2)]
  exact (div_le_self (abs_nonneg _) hd).trans hb

end DufetelleMath.MathematicalFinance
