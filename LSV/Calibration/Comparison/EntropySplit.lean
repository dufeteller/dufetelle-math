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


/-! # A signed splitting of the mixed flux in relative entropy

The split uses two copies of the price derivative and subtracts one
copy of the factor derivative. See docs/ENTROPY_SPLIT.md for definitions
of the scores and the analytical integration by parts.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.EntropySplit

/-- s and h are the price and factor volatilities. z is the square
root of the ratio of conditional means. No division by correlation. -/
theorem signed_split (s h ρ z u v θ Z X Y : ℝ) :
    s^2*u*(u-θ+(1-z^2)*Z) + h^2*v^2 +
      4*s*h*v*(ρ*(u-θ/2)+(1-z)*X) -
      2*s*h*u*(ρ*v+(1-z)*Y) =
    let g := s*(u-θ)
    let k := h*v
    let L := (1-z^2)*s*Z-2*(1-z)*h*Y
    let N := 4*(1-z)*s*X
    g^2+k^2+2*ρ*g*k + g*L+k*N + θ*s*(g+L) := by
  dsimp
  ring

/-- The gap is exactly the pointwise ellipticity gap. -/
theorem principal (g k ρ : ℝ) :
    (1-|ρ|)*(g^2+k^2) ≤ g^2+k^2+2*ρ*g*k := by
  rcases le_total 0 ρ with h|h
  · rw [abs_of_nonneg h]
    linarith [mul_nonneg h (sq_nonneg (g+k))]
  · rw [abs_of_nonpos h]
    linarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (g-k))]

theorem local_absorption {ρ : ℝ} (hr : |ρ| < 1) (g k L N : ℝ) :
    (1-|ρ|)*(g^2+k^2)/2 - (L^2+N^2)/(2*(1-|ρ|)) ≤
      g^2+k^2+2*ρ*g*k + g*L+k*N := by
  have hp := sub_pos.mpr hr
  apply le_trans _ (add_le_add_left (add_le_add_left (principal g k ρ) (g*L)) (k*N))
  field_simp
  linarith only [sq_nonneg ((1-|ρ|)*g+L),sq_nonneg ((1-|ρ|)*k+N)]

/-- The nonlocal mean correction only multiplies an averaged residual.
U is the mean price score difference, W the mean corrected gradient. -/
theorem mean_cost {D E C S B U W R : ℝ} (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hu : U^2 ≤ S*E) (hw : W^2 ≤ C*D) (hr : R^2 ≤ B*E) :
    -(D/4 + (C*B+(S+B)/2)*E) ≤ (U-W)*R := by
  have hh : W*R ≤ D/4+C*R^2 := by
    have h : (W*R)^2 ≤ (D/4+C*R^2)^2 := by
      linarith only [sq_nonneg (D/4-C*R^2),
        mul_le_mul_of_nonneg_right hw (sq_nonneg R)]
    nlinarith [mul_nonneg hc (sq_nonneg R)]
  linarith [sq_nonneg (U+R), mul_le_mul_of_nonneg_left hr hc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrated estimate with variable correlation and no contrast
threshold. The score and inverse-gap bounds are explicit inputs. -/
theorem section_estimate {g k ρ L N : Ω → ℝ} {E C S B J U W R : ℝ}
    (hρ : ∀ᵐ y ∂μ, |ρ y| < 1)
    (hd : Integrable (fun y => (1-|ρ y|)*(g y^2+k y^2)) μ)
    (hf : Integrable (fun y => (L y^2+N y^2)/(2*(1-|ρ y|))) μ)
    (hi : Integrable (fun y => g y^2+k y^2+2*ρ y*g y*k y+g y*L y+k y*N y) μ)
    (hc : 0 ≤ C) (hu : U^2 ≤ S*E)
    (hw : W^2 ≤ C*(∫ y, (1-|ρ y|)*(g y^2+k y^2) ∂μ))
    (hr : R^2 ≤ B*E)
    (hj : (∫ y, (L y^2+N y^2)/(2*(1-|ρ y|)) ∂μ) ≤ J*E) :
    (∫ y, (1-|ρ y|)*(g y^2+k y^2) ∂μ)/4 - (J+C*B+(S+B)/2)*E ≤
      (∫ y, g y^2+k y^2+2*ρ y*g y*k y+g y*L y+k y*N y ∂μ)+(U-W)*R := by
  have hn : 0 ≤ (∫ y, (1-|ρ y|)*(g y^2+k y^2) ∂μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [hρ] with y hy
    exact mul_nonneg (sub_nonneg.mpr hy.le) (by positivity)
  have hl := integral_mono_ae ((hd.div_const 2).sub hf) hi (by
    filter_upwards [hρ] with y hy
    exact local_absorption hy _ _ _ _)
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (hd.div_const _) hf, integral_div] at hl
  linarith only [mean_cost hn hc hu hw hr, hl, hj]

end LSV.Calibration.Comparison.EntropySplit
