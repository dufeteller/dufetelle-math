/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedVerticalGenerator

/-! Test functions for the physical generator on the whole factor line. -/

open Function Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)

/-- Derivative in log price in the joint price and factor coordinates. -/
noncomputable def cirPricePartial (v : X) (z : Z) := fderiv ℝ v z (1,0)

/-- Compact smooth physical tests may be nonzero at factor zero. -/
def IsCIRGeneratorTest (v : X) : Prop := ContDiff ℝ ∞ v ∧ HasCompactSupport v

/-- The spatial generator, with price variance A times the normalized factor
and covariance C times the factor. -/
noncomputable def cirPhysicalSpatialGenerator (ν rate ξ : ℝ) (A C : ℝ → ℝ) (v : X) (z : Z) :=
  (rate*z.2/ν)*(A z.1/2)*(cirPricePartial (cirPricePartial v) z - cirPricePartial v z) +
  C z.1*z.2*cirFactorPartial (cirPricePartial v) z +
  ξ^2/2*((ν-rate*z.2)*cirFactorPartial v z + z.2*cirFactorPartial (cirFactorPartial v) z)

variable {v : X}

theorem IsCIRGeneratorTest.price (h : IsCIRGeneratorTest v) :
    IsCIRGeneratorTest (cirPricePartial v) :=
  ⟨((contDiff_infty_iff_fderiv.mp h.1).2).clm_apply contDiff_const,
    h.2.fderiv_apply (𝕜 := ℝ) (1,0)⟩

theorem IsCIRGeneratorTest.factor (h : IsCIRGeneratorTest v) :
    IsCIRGeneratorTest (cirFactorPartial v) :=
  ⟨((contDiff_infty_iff_fderiv.mp h.1).2).clm_apply contDiff_const,
    h.2.fderiv_apply (𝕜 := ℝ) (0,1)⟩

theorem IsCIRGeneratorTest.price_slice (h : IsCIRGeneratorTest v) (x y : ℝ) :
    HasDerivAt (fun s => v (s,y)) (cirPricePartial v (x,y)) x :=
  ((h.1.differentiable (by simp)) (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem IsCIRGeneratorTest.factor_slice (h : IsCIRGeneratorTest v) (x y : ℝ) :
    HasDerivAt (fun s => v (x,s)) (cirFactorPartial v (x,y)) y :=
  ((h.1.differentiable (by simp)) (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem IsCIRGeneratorTest.weight (h : IsCIRGeneratorTest v) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    IsCIRGeneratorTest (fun z => F z.1 * v z) :=
  ⟨(hF.comp contDiff_fst).mul h.1,h.2.mul_left⟩

theorem IsCIRGeneratorTest.weight_factor (h : IsCIRGeneratorTest v) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    cirFactorPartial (fun z => F z.1 * v z) = fun z => F z.1 * cirFactorPartial v z := by
  funext z
  exact ((h.weight hF).factor_slice z.1 z.2).unique ((h.factor_slice z.1 z.2).const_mul (F z.1))

theorem IsCIRGeneratorTest.weight_price (h : IsCIRGeneratorTest v) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (z : Z) :
    cirPricePartial (fun z => F z.1 * v z) z =
      deriv F z.1 * v z + F z.1 * cirPricePartial v z :=
  ((h.weight hF).price_slice z.1 z.2).unique
    (((hF.differentiable (by simp)) z.1).hasDerivAt.mul (h.price_slice z.1 z.2))

theorem IsCIRGeneratorTest.generator (h : IsCIRGeneratorTest v) (ν rate ξ : ℝ)
    {A C : ℝ → ℝ} (ha : Continuous A) (hc : Continuous C) :
    Continuous (cirPhysicalSpatialGenerator ν rate ξ A C v) ∧
      HasCompactSupport (cirPhysicalSpatialGenerator ν rate ξ A C v) := by
  have h₁ := h.price.1.continuous
  have h₂ := h.price.price.1.continuous
  have h₃ := h.price.factor.1.continuous
  have h₄ := h.factor.1.continuous
  have h₅ := h.factor.factor.1.continuous
  unfold cirPhysicalSpatialGenerator
  constructor
  · fun_prop
  exact (((h.price.price.2.sub h.price.2).mul_left).add h.price.factor.2.mul_left).add
    ((h.factor.2.mul_left.add h.factor.factor.2.mul_left).mul_left)

end DufetelleMath.MathematicalFinance
