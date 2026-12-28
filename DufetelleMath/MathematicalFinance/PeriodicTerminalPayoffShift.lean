/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicBochnerSobolevDifference
import DufetelleMath.MathematicalFinance.PeriodicCoefficientLipschitz
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Spatial Lipschitz control for terminal periodic payoffs. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ENNReal InnerProductSpace NNReal

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)

local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

/-- The real pivot shift of a spatially Lipschitz payoff is Lipschitz
in the rectangle L² norm. -/
theorem norm_periodicUnitPivotTranslate_sub_le (u : E) (f : ℝ × ℝ → ℝ)
    (hu : u =ᵐ[ν] f) (hp : PeriodicXY f 1 1) (B : ℝ≥0)
    (hB : LipschitzWith B f) (c : ℝ × ℝ) :
    ‖periodicUnitPivotTranslateEquiv c u - u‖ ≤ B * ‖c‖ := by
  let P := periodicUnitPivotTranslateEquiv c
  let b : ℝ := B * ‖c‖
  let w : E := Lp.const 2 ν b
  have hshift : P u =ᵐ[ν] fun z => f (z+c) :=
    periodicRectangleRealTranslate_coeFn_of_periodic zero_lt_one zero_lt_one u f hB.continuous hp hu c
  have h : ∀ᵐ z ∂ν, ‖(P u - u) z‖ ≤ ‖w z‖ := by
    filter_upwards [Lp.coeFn_sub (P u) u,hshift,hu,Lp.coeFn_const (p := 2) (μ := ν) (c := b)]
      with z hz hs hU hw
    change w z = b at hw
    rw [hz,Pi.sub_apply,hs,hU,hw,Real.norm_of_nonneg (show 0 ≤ b from by positivity)]
    exact norm_periodicCoefficient_add_shift_sub_le f hB c z
  refine (Lp.norm_le_norm_of_ae_le h).trans_eq ?_
  change ‖Lp.const 2 ν b‖ = b
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num)]
  simp [measureReal_def,Real.norm_of_nonneg (show 0 ≤ b from by positivity)]

/-- The shift of the pivot functional is controlled by the L² increment
of the representing terminal payoff. -/
theorem norm_periodicUnitTerminalPayoff_translate_sub_le_pivot (u : E) (c : ℝ × ℝ) :
    ‖(innerSL ℝ u).comp (periodicUnitPivotTranslateEquiv c).symm.toContinuousLinearEquiv.toContinuousLinearMap -
      innerSL ℝ u‖ ≤ ‖periodicUnitPivotTranslateEquiv c u - u‖ := by
  let P := periodicUnitPivotTranslateEquiv c
  have h : (innerSL ℝ u).comp P.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      innerSL ℝ (P u) := by
    apply ContinuousLinearMap.ext
    intro v
    change ⟪u,P.symm v⟫_ℝ = ⟪P u,v⟫_ℝ
    rw [← P.inner_map_map u (P.symm v), P.apply_symm_apply]
  change ‖(innerSL ℝ u).comp P.symm.toContinuousLinearEquiv.toContinuousLinearMap - innerSL ℝ u‖ ≤ _
  rw [h,← map_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (P u - u))
  intro v
  change ‖⟪P u - u,v⟫_ℝ‖ ≤ ‖P u - u‖ * ‖v‖
  exact norm_inner_le_norm (P u - u) v

/-- For a spatially Lipschitz representative, the shifted pivot
functional inherits the same Lipschitz bound. -/
theorem norm_periodicUnitTerminalPayoff_translate_sub_le (u : E) (f : ℝ × ℝ → ℝ)
    (hu : u =ᵐ[ν] f) (hp : PeriodicXY f 1 1) (B : ℝ≥0)
    (hB : LipschitzWith B f) (c : ℝ × ℝ) :
    ‖(innerSL ℝ u).comp (periodicUnitPivotTranslateEquiv c).symm.toContinuousLinearEquiv.toContinuousLinearMap -
      innerSL ℝ u‖ ≤ B * ‖c‖ :=
  (norm_periodicUnitTerminalPayoff_translate_sub_le_pivot u c).trans
    (norm_periodicUnitPivotTranslate_sub_le u f hu hp B hB c)

private abbrev H := ↥(periodicSobolevH1 1 1)

private theorem norm_unitTorusTranslation_sub_le_of_derivative (f g : TorusState) (ax : Fin 2) (δ : ℝ)
    (hg : ∀ n : Fin 2 → ℤ, ⟪UnitAddTorus.mFourierBasis n,g⟫_ℂ =
      rectangleDerivativeMultiplier 1 (n ax) * ⟪UnitAddTorus.mFourierBasis n,f⟫_ℂ) :
    ‖unitTorusTranslation (unitTorusAxisShift ax δ) f - f‖ ≤ ‖δ‖ * ‖g‖ := by
  let J := UnitAddTorus.mFourierBasis (d := Fin 2)
  let z := unitTorusTranslation (unitTorusAxisShift ax δ) f - f
  have h : ‖J.repr z‖ ≤ ‖J.repr ((δ : ℂ) • g)‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    simp only [HilbertBasis.repr_apply_apply]
    change ‖⟪UnitAddTorus.mFourierBasis n,z⟫_ℂ‖ ≤ ‖⟪UnitAddTorus.mFourierBasis n,(δ : ℂ) • g⟫_ℂ‖
    rw [inner_smul_right, hg n, norm_mul, norm_mul]
    dsimp only [z]
    rw [inner_sub_right,unitTorusTranslation_fourier_coeff,← sub_one_mul,norm_mul,
      unitTorus_mFourier_axis_shift,Complex.norm_real]
    have he : ‖rectangleDerivativeMultiplier 1 (n ax)‖ = ‖2 * Real.pi * (n ax : ℝ)‖ := by
      simp only [rectangleDerivativeMultiplier, div_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Analysis.norm_fourierTranslationDifference_le δ (2 * Real.pi * n ax)) (norm_nonneg _)
  rw [J.repr.norm_map,J.repr.norm_map,norm_smul,Complex.norm_real] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- The axial L² translation estimate for an arbitrary periodic H¹ payoff.
The right-hand side uses the original weak energy norm of its jet. -/
theorem norm_periodicH1TerminalPayoff_axis_shift_sub_le (f : H) (ax : Fin 2) (δ : ℝ) :
    ‖periodicUnitPivotTranslateEquiv (unitRectangleAxisVector ax δ) f.val.1 - f.val.1‖ ≤
      ‖δ‖ * ‖f‖ := by
  let J := periodicUnitRectangleFourierChart
  let g : E := if ax = 0 then f.val.2.1 else f.val.2.2
  have hg (n : Fin 2 → ℤ) : ⟪UnitAddTorus.mFourierBasis n,J g⟫_ℂ =
      rectangleDerivativeMultiplier 1 (n ax) * ⟪UnitAddTorus.mFourierBasis n,J f.val.1⟫_ℂ := by
    let U := rectangleIsometry (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one
    have h (w : E) : ⟪UnitAddTorus.mFourierBasis n,J w⟫_ℂ =
        ⟪rectangleFourierBasis zero_lt_one zero_lt_one n,
          Complex.ofRealCLM.compLpL 2 ((cellMeasure 1).prod (cellMeasure 1)) w⟫_ℂ := by
      change ⟪UnitAddTorus.mFourierBasis n,U.symm (realLpComplexification _ w)⟫_ℂ =
        ⟪U (UnitAddTorus.mFourierBasis n),realLpComplexification _ w⟫_ℂ
      rw [← U.inner_map_map, U.apply_symm_apply]
    rw [h,h]
    have axes : ax = 0 ∨ ax = 1 := by fin_cases ax <;> decide
    rcases axes with h₀ | h₁
    · simp only [g,h₀]
      exact (periodicSobolevH1_fourier_tests zero_lt_one zero_lt_one f n).1
    · simp only [g,h₁,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      exact (periodicSobolevH1_fourier_tests zero_lt_one zero_lt_one f n).2
  let c := unitRectangleAxisVector ax δ
  have hx : J (periodicUnitPivotTranslateEquiv c f.val.1) =
      unitTorusTranslation (unitTorusAxisShift ax δ) (J f.val.1) := by
    rw [← normalizedTorusPoint_unitRectangleAxisVector]
    exact periodicRectangleRealTranslate_fourier_chart zero_lt_one zero_lt_one _ _
  have h := norm_unitTorusTranslation_sub_le_of_derivative (J f.val.1) (J g) ax δ hg
  rw [← hx,← map_sub,J.norm_map,J.norm_map] at h
  have hG : ‖g‖ ≤ ‖f‖ := by
    by_cases ha : ax = 0
    · exact (show ‖g‖ = ‖f.val.2.1‖ by simp [g,ha]) ▸ (norm_fst_le f.val.2).trans (norm_snd_le f.val)
    · exact (show ‖g‖ = ‖f.val.2.2‖ by simp [g,ha]) ▸ (norm_snd_le f.val.2).trans (norm_snd_le f.val)
  exact h.trans (mul_le_mul_of_nonneg_left hG (norm_nonneg δ))

/-- A periodic H¹ payoff has an axial increment bound as a terminal
functional on the pivot L² space. -/
theorem norm_periodicH1TerminalPayoff_axis_functional_sub_le (f : H) (ax : Fin 2) (δ : ℝ) :
    let P := periodicUnitPivotTranslateEquiv (unitRectangleAxisVector ax δ)
    let Φ := innerSL ℝ f.val.1
    ‖Φ.comp P.symm.toContinuousLinearEquiv.toContinuousLinearMap - Φ‖ ≤ ‖δ‖ * ‖f‖ :=
  (norm_periodicUnitTerminalPayoff_translate_sub_le_pivot f.val.1 (unitRectangleAxisVector ax δ)).trans
    (norm_periodicH1TerminalPayoff_axis_shift_sub_le f ax δ)


end
end DufetelleMath.MathematicalFinance
