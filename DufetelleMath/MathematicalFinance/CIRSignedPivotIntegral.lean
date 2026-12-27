/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalTraceIntegral

/-! Signed observations of an arbitrary light pivot in physical coordinates. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)

include hν hr in
/-- The physical reference is used also for signed states. No
normalization or positivity condition on the input is needed. -/
theorem integral_cirPriceGammaLaw_pivot {Q f : ℝ → ℝ} (hp : IsCIRProbabilityReference ν rate Q)
    (hf : ∀ x, f x = Q x / cirPriceBandWeight j x) (v : H) (φ : ℝ × ℝ → ℝ) :
    (∫ z, v z * φ z ∂cirPriceGammaLaw ν rate Q) =
      ∫ z, v z * (f z.1 * φ z) ∂μ := by
  let d (z : ℝ × ℝ) := ENNReal.ofReal (Q z.1 / cirPriceBandWeight j z.1)
  have hd : Measurable d :=
    ((hp.1.comp measurable_fst).div
      ((continuous_cirPriceBandWeight j).measurable.comp measurable_fst)).ennreal_ofReal
  have ht : ∀ᵐ z ∂μ, d z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr j Q hp.1,
    integral_withDensity_eq_integral_toReal_smul hd ht]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change (d z).toReal • (v z * φ z) = v z * (f z.1 * φ z)
  unfold d
  rw [smul_eq_mul,hf,ENNReal.toReal_ofReal (div_nonneg (hp.2.1 z.1) (cirPriceBandWeight_pos j z.1).le),
    mul_left_comm]

include hν hr in
theorem inner_cirPriceGammaLaw_pivot {Q f : ℝ → ℝ} (hp : IsCIRProbabilityReference ν rate Q)
    (hf : ∀ x, f x = Q x / cirPriceBandWeight j x) (v u : H) (φ : ℝ × ℝ → ℝ)
    (hu : ∀ᵐ z ∂μ, u z = f z.1 * φ z) :
    ⟪v,u⟫_ℝ = ∫ z, v z * φ z ∂cirPriceGammaLaw ν rate Q := by
  rw [integral_cirPriceGammaLaw_pivot hν hr j hp hf,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  rw [Real.inner_apply,hz]

include hν hr in
theorem inner_cirPriceGammaLaw_mass {Q f : ℝ → ℝ} (hp : IsCIRProbabilityReference ν rate Q)
    (hf : ∀ x, f x = Q x / cirPriceBandWeight j x) (v u : H)
    (hu : ∀ᵐ z ∂μ, u z = f z.1) :
    ⟪v,u⟫_ℝ = ∫ z, v z ∂cirPriceGammaLaw ν rate Q := by
  simpa only [mul_one] using inner_cirPriceGammaLaw_pivot hν hr j hp hf v u (fun _ => 1)
    (hu.mono fun z hz => hz.trans (mul_one _).symm)

end DufetelleMath.MathematicalFinance
