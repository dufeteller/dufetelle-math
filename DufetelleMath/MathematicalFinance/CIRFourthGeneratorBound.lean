/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorGrowth

/-! Uniform fourth-power estimate for the physical generator. -/

open Function Set
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)

/-- The subtracted constant makes the fourth-power test vanish off the original support. -/
theorem IsCIRGeneratorTest.centered_fourth {f : X} (hf : IsCIRGeneratorTest f) (a : ℝ) :
    IsCIRGeneratorTest (fun z => (f z-a)^4-a^4) := by
  refine ⟨((hf.1.sub contDiff_const).pow 4).sub contDiff_const, ?_⟩
  apply hf.2.mono'
  intro z hz
  by_contra hn
  apply hz
  simp only [image_eq_zero_of_notMem_tsupport hn]
  ring

private theorem centeredFourth_deriv {u : ℝ → ℝ} {x p : ℝ}
    (hu : HasDerivAt u p x) (a : ℝ) :
    HasDerivAt (fun t => (u t-a)^4-a^4) (4*(u x-a)^3*p) x := by
  refine (((hu.sub_const a).fun_pow 4).sub_const (a^4)).congr_deriv ?_
  norm_num

private theorem centeredFourth_second {u v : ℝ → ℝ} {x p q : ℝ}
    (hu : HasDerivAt u p x) (hv : HasDerivAt v q x) (a : ℝ) :
    HasDerivAt (fun t => 4*(u t-a)^3*v t)
      (12*(u x-a)^2*p*v x + 4*(u x-a)^3*q) x := by
  refine ((((hu.sub_const a).fun_pow 3).const_mul 4).fun_mul hv).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem fourth_first_bound {p M : ℝ} (d : ℝ) (hp : |p| ≤ M) :
    |4*d^3*p| ≤ 12*|d|^2*M*M + 4*|d|^3*M := by
  have hM := (abs_nonneg _).trans hp
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  gcongr

private theorem fourth_second_bound {p q r M : ℝ} (d : ℝ)
    (hp : |p| ≤ M) (hq : |q| ≤ M) (hr : |r| ≤ M) :
    |12*d^2*p*q + 4*d^3*r| ≤ 12*|d|^2*M*M + 4*|d|^3*M := by
  have hM := (abs_nonneg _).trans hp
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  gcongr

private theorem fourth_derivative_bounds {f : X} (hf : IsCIRGeneratorTest f) {M : ℝ}
    (z : Z)
    (hm : |cirPricePartial f z| ≤ M ∧ |cirFactorPartial f z| ≤ M ∧
      |cirPricePartial (cirPricePartial f) z| ≤ M ∧
      |cirFactorPartial (cirPricePartial f) z| ≤ M ∧
      |cirFactorPartial (cirFactorPartial f) z| ≤ M) (a : ℝ) :
    let w : X := fun z => (f z-a)^4-a^4
    let K := 12*|f z-a|^2*M*M + 4*|f z-a|^3*M
    |cirPricePartial w z| ≤ K ∧ |cirPricePartial (cirPricePartial w) z| ≤ K ∧
      |cirFactorPartial (cirPricePartial w) z| ≤ K ∧ |cirFactorPartial w z| ≤ K ∧
      |cirFactorPartial (cirFactorPartial w) z| ≤ K := by
  intro w K
  have hw : IsCIRGeneratorTest w := hf.centered_fourth a
  have hx : cirPricePartial w = fun z => 4*(f z-a)^3*cirPricePartial f z := by
    funext u
    exact (hw.price_slice u.1 u.2).unique (centeredFourth_deriv (hf.price_slice u.1 u.2) a)
  have hy : cirFactorPartial w = fun z => 4*(f z-a)^3*cirFactorPartial f z := by
    funext u
    exact (hw.factor_slice u.1 u.2).unique (centeredFourth_deriv (hf.factor_slice u.1 u.2) a)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]
    exact fourth_first_bound _ h₁
  · have h := hw.price.price_slice z.1 z.2
    rw [hx] at h ⊢
    rw [h.unique (centeredFourth_second (hf.price_slice z.1 z.2)
      (hf.price.price_slice z.1 z.2) a)]
    exact fourth_second_bound _ h₁ h₁ h₃
  · have h := hw.price.factor_slice z.1 z.2
    rw [hx] at h ⊢
    rw [h.unique (centeredFourth_second (hf.factor_slice z.1 z.2)
      (hf.price.factor_slice z.1 z.2) a)]
    exact fourth_second_bound _ h₂ h₁ h₄
  · rw [hy]
    exact fourth_first_bound _ h₂
  · have h := hw.factor.factor_slice z.1 z.2
    rw [hy] at h ⊢
    rw [h.unique (centeredFourth_second (hf.factor_slice z.1 z.2)
      (hf.factor.factor_slice z.1 z.2) a)]
    exact fourth_second_bound _ h₂ h₂ h₅

private theorem fourth_quadratic_young (D R x h : ℝ) (hR : 1 ≤ R) (hh : 0 < h) :
    D*R*x^2 ≤ x^4/(4*h) + D^2*h*R^4 := by
  calc
    _ ≤ x^4/(4*h) + D^2*h*R^2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      apply sub_nonneg.mp
      rw [show x^4 - (D*R*x^2 - D^2*h*R^2)*(4*h) = (x^2-2*D*h*R)^2 by ring]
      exact sq_nonneg _
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 2 ≤ 4)) (by positivity)) _

private theorem fourth_cubic_young (F R x h T : ℝ) (hh : 0 < h) (ht : h ≤ T) :
    F*R*x^3 ≤ x^4/(4*h) + (27/4*F^4*T^2)*h*R^4 := by
  calc
    _ ≤ x^4/(4*h) + (27/4*F^4*h^2)*h*R^4 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      apply sub_nonneg.mp
      rw [show x^4 - (F*R*x^3 - (27/4*F^4*h^2)*h*R^4)*(4*h) =
        (x-3*(F*R*h))^2*((x+F*R*h)^2+2*(F*R*h)^2) by ring]
      positivity
    _ ≤ _ := by gcongr

private theorem fourth_young (B M T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u y h : ℝ), 0 < h → h ≤ T →
      B*(1+|y|)*(12*|u|^2*M*M + 4*|u|^3*M) ≤ u^4/(2*h) + K*h*(1+|y|)^4 := by
  let D := B*12*M^2
  let F := B*4*M
  refine ⟨D^2 + 27/4*F^4*T^2, by positivity, ?_⟩
  intro u y h hh ht
  let R := 1+|y|
  have hR : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  calc
    _ = D*R*|u|^2 + F*R*|u|^3 := by unfold D F R; ring
    _ ≤ _ := (add_le_add (fourth_quadratic_young D R |u| h hR hh)
      (fourth_cubic_young F R |u| h T hh ht)).trans (le_of_eq (by
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u^4)]
        unfold R
        ring))

/-- Uniform in the centering constant and the test, with no price moment in the remainder. -/
theorem exists_cirFourthGeneratorBound (ν rate ξ M N T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × ℝ → ℝ), IsCIRGeneratorTest f →
      (∀ z, |cirPricePartial f z| ≤ M ∧ |cirFactorPartial f z| ≤ M ∧
        |cirPricePartial (cirPricePartial f) z| ≤ M ∧
        |cirFactorPartial (cirPricePartial f) z| ≤ M ∧
        |cirFactorPartial (cirFactorPartial f) z| ≤ M) →
      ∀ a : ℝ, IsCIRGeneratorTest (fun z => (f z-a)^4-a^4) ∧
        ∀ (A C : ℝ → ℝ), (∀ x, |A x| ≤ N) → (∀ x, |C x| ≤ N) →
        ∀ h : ℝ, 0 < h → h ≤ T → ∀ z,
          cirPhysicalSpatialGenerator ν rate ξ A C (fun z => (f z-a)^4-a^4) z ≤
            (f z-a)^4 / (2*h) + K*h*(1+|z.2|)^4 := by
  obtain ⟨B, -, hB⟩ := exists_cirPhysicalSpatialGenerator_linear_bound ν rate ξ N N
  obtain ⟨K, hK, hk⟩ := fourth_young B M T
  refine ⟨K, hK, ?_⟩
  intro f hf hm a
  refine ⟨hf.centered_fourth a, ?_⟩
  intro A C hA hC h hh ht z
  obtain ⟨hx,hxx,hxy,hy,hyy⟩ := fourth_derivative_bounds hf z (hm z) a
  have hM := (abs_nonneg _).trans (hm z).1
  have hg := hB (12*|f z-a|^2*M*M + 4*|f z-a|^3*M) (by positivity)
    A C (fun z => (f z-a)^4-a^4) z (hA _) (hC _) hx hxx hxy hy hyy
  rw [Real.norm_eq_abs] at hg
  exact (le_abs_self _).trans (hg.trans (hk (f z-a) z.2 h hh ht))

end DufetelleMath.MathematicalFinance
