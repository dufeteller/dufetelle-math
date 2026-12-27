/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorAdjointSums

/-! The two adjoint identities for a smooth joint test with price profiles. -/

open Filter MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

/-- The price coefficient includes the density ratio and one half of
the normalized price variance. -/
noncomputable def cirGeneratorPriceAdjoint (u : V) (P : ℝ → ℝ) (v : X) :=
  cirPriceAdjointSum j u (fun z => P z.1 * dx v z)
    (fun z => deriv P z.1 * dx v z + P z.1 * dx (dx v) z)

/-- The vertical identity treats the mixed and pure factor terms together.
The two profiles depend only on price, with no differentiation in price here. -/
noncomputable def cirGeneratorFactorAdjoint (u : V) (K R : ℝ → ℝ) (v : X) :=
  cirFactorAdjointSum j u (fun z => K z.1 * dx v z + R z.1 * dy v z)
    (fun z => K z.1 * dy (dx v) z + R z.1 * dy (dy v) z)

include hν hr

theorem cirGeneratorPriceAdjoint_integral (u : V) {P : ℝ → ℝ} {v : X}
    (hp : ContDiff ℝ 1 P) (hv : IsCIRGeneratorTest v) :
    Integrable (cirGeneratorPriceAdjoint j u P v) μ ∧
      (∫ z, cirGeneratorPriceAdjoint j u P v z ∂μ) = 0 := by
  refine cirPriceAdjointSum_integral hν hr j u _ _ ?_ ?_ ?_ ?_ ?_
  · exact (hp.continuous.comp continuous_fst).mul hv.price.1.continuous
  · exact (((hp.continuous_deriv le_rfl).comp continuous_fst).mul hv.price.1.continuous).add
      ((hp.continuous.comp continuous_fst).mul hv.price.price.1.continuous)
  · exact hv.price.2.mul_left
  · exact hv.price.2.mul_left.add hv.price.price.2.mul_left
  exact fun x y => ((hp.differentiable (by simp)) x).hasDerivAt.mul (hv.price.price_slice x y)

theorem cirGeneratorFactorAdjoint_integral (u : V) {K R : ℝ → ℝ} {v : X}
    (hk : Continuous K) (hr' : Continuous R) (hv : IsCIRGeneratorTest v) :
    Integrable (cirGeneratorFactorAdjoint j u K R v) μ ∧
      (∫ z, cirGeneratorFactorAdjoint j u K R v z ∂μ) = 0 := by
  refine cirFactorAdjointSum_integral hν hr j u _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((hk.comp continuous_fst).mul hv.price.1.continuous).add
      ((hr'.comp continuous_fst).mul hv.factor.1.continuous)
  · exact ((hk.comp continuous_fst).mul hv.price.factor.1.continuous).add
      ((hr'.comp continuous_fst).mul hv.factor.factor.1.continuous)
  · exact hv.price.2.mul_left.add hv.factor.2.mul_left
  · exact hv.price.factor.2.mul_left.add hv.factor.factor.2.mul_left
  · intro x
    have h : ContDiff ℝ ∞ (fun y : ℝ => (x,y)) := contDiff_const.prodMk contDiff_id
    exact ((contDiff_const (c := K x)).mul (hv.price.1.comp h)).add
      ((contDiff_const (c := R x)).mul (hv.factor.1.comp h))
  intro x y
  exact ((hv.price.factor_slice x y).const_mul (K x)).add
    ((hv.factor.factor_slice x y).const_mul (R x))

end DufetelleMath.MathematicalFinance
