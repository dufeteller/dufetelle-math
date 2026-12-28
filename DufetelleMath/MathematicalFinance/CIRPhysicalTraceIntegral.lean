/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityReference

/-! Integrals against a physical law expressed in a light localization band. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "Z" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)

include hν hr in
/-- A joint integral under the positive relative law is an integral of
the shifted light state against the weighted observable. -/
theorem integral_cirPriceGammaLaw_relative (p f : ℝ → ℝ)
    (hp : IsCIRProbabilityReference ν rate p)
    (hf : ∀ x, f x = p x / cirPriceBandWeight j x) (u : H)
    (hu : ∀ᵐ z ∂μ, 0 ≤ 1 + u z) (ψ : Z → ℝ) :
    (∫ z, ψ z ∂(cirPriceGammaLaw ν rate p).withDensity (fun z => ENNReal.ofReal (1 + u z))) =
      ∫ z, (1 + u z) * (f z.1 * ψ z) ∂μ := by
  let b (z : Z) := ENNReal.ofReal (p z.1 / cirPriceBandWeight j z.1)
  let d (z : Z) := ENNReal.ofReal (1 + u z)
  have hb : Measurable b :=
    ((hp.1.comp measurable_fst).div
      ((continuous_cirPriceBandWeight j).measurable.comp measurable_fst)).ennreal_ofReal
  have hd : Measurable d :=
    (measurable_const.add (Lp.stronglyMeasurable u).measurable).ennreal_ofReal
  have ht : ∀ᵐ z ∂μ, (b*d) z < ⊤ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hm : (cirPriceGammaLaw ν rate p).withDensity d = (μ).withDensity (b*d) := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr j p hp.1]
    exact (withDensity_mul _ hb hd).symm
  refine (congrArg (fun m : Measure Z => ∫ z, ψ z ∂m) hm).trans ?_
  refine (integral_withDensity_eq_integral_toReal_smul (hb.mul hd) ht ψ).trans ?_
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  change (b z * d z).toReal • ψ z = _
  rw [ENNReal.toReal_mul,smul_eq_mul,hf]
  unfold b d
  rw [ENNReal.toReal_ofReal (div_nonneg (hp.2.1 z.1) (cirPriceBandWeight_pos j z.1).le),
    ENNReal.toReal_ofReal hz]
  ring

/-- Joint test observation on a continuous trace. -/
theorem inner_cirLightTrace_test (e u v : H) (f : ℝ → ℝ) (φ : Z → ℝ)
    (he : ∀ᵐ z ∂μ, e z = 1) (hv : ∀ᵐ z ∂μ, v z = f z.1 * φ z) :
    ⟪e + u,v⟫_ℝ = ∫ z, (1 + u z) * (f z.1 * φ z) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add e u,he,hv] with z hz h₁ h₂
  rw [Real.inner_apply,hz,Pi.add_apply,h₁,h₂]

end DufetelleMath.MathematicalFinance
