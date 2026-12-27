/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeEnergyScalarMomentJet
import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy

/-! Passage from a light pivot mass identity to a physical probability measure. -/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  (p : ℝ → ℝ) (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)

local notation "γ" => gammaMeasure ν rate
local notation "ρ" => (volume.withDensity (ENNReal.ofReal ∘ p)).prod γ
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "w" => cirPriceBandWeight j
local notation "D" => (fun z : ℝ × ℝ => ENNReal.ofReal (p z.1 / w z.1))

include hν hr hp

/-- For every localization center, weighting the light pivot by the
price-density ratio gives the reference product measure. -/
theorem cirLightEnergyMeasure_withDensity_price :
    ρ = (μ).withDensity D := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hw := (continuous_cirPriceBandWeight j).measurable
  have hd : Measurable D := ((hp.comp measurable_fst).div (hw.comp measurable_fst)).ennreal_ofReal
  rw [cirLightEnergyMeasure_eq_prod]
  have hw' : Measurable (ENNReal.ofReal ∘ w) := hw.ennreal_ofReal
  have hp' : Measurable (ENNReal.ofReal ∘ p) := hp.ennreal_ofReal
  rw [prod_withDensity_left hp',prod_withDensity_left hw']
  refine Eq.trans ?_ (withDensity_mul (volume.prod γ) (hw'.comp measurable_fst) hd)
  refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
  change ENNReal.ofReal (p z.1) = ENNReal.ofReal (w z.1) * ENNReal.ofReal (p z.1 / w z.1)
  rw [← ENNReal.ofReal_mul (cirPriceBandWeight_pos j z.1).le,
    mul_div_cancel₀ _ (cirPriceBandWeight_pos j z.1).ne']

include hp₀

/-- When the test pivot realizes the price-density ratio, every light
state is integrable under the physical reference. Its integral is exactly
its Hilbert pairing with that test, independently of the representatives. -/
theorem cirLightEnergyMeasure_integral_reference (h u : H)
    (hh : ∀ᵐ z ∂μ, h z = p z.1 / w z.1) :
    Integrable (fun z => u z) ρ ∧ (∫ z, u z ∂ρ) = ⟪u,h⟫_ℝ := by
  have hw := (continuous_cirPriceBandWeight j).measurable
  have hd : Measurable D := ((hp.comp measurable_fst).div (hw.comp measurable_fst)).ennreal_ofReal
  have hf : ∀ᵐ z ∂μ, D z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => (D z).toReal • u z) =ᵐ[μ] fun z => ⟪u z,h z⟫_ℝ := by
    filter_upwards [hh] with z hz
    rw [ENNReal.toReal_ofReal (div_nonneg (hp₀ z.1) (cirPriceBandWeight_pos j z.1).le),
      smul_eq_mul,Real.inner_apply,hz]
    ring
  rw [cirLightEnergyMeasure_withDensity_price hν hr j p hp]
  exact ⟨(integrable_withDensity_iff_integrable_smul' hd hf).mpr
    ((L2.integrable_inner u h).congr he.symm),
    (integral_withDensity_eq_integral_toReal_smul hd hf _).trans
      ((integral_congr_ae he).trans (L2.inner_def u h).symm)⟩

/-- Nonnegativity and the zero mass pairing of a perturbation yield a
probability at a fixed date, with no assumption of conditional centering. -/
theorem isProbabilityMeasure_cirRelativeLaw [IsProbabilityMeasure ρ] (h u : H)
    (hh : ∀ᵐ z ∂μ, h z = p z.1 / w z.1)
    (hu : ∀ᵐ z ∂μ, 0 ≤ 1 + u z) (he : ⟪u,h⟫_ℝ = 0) :
    IsProbabilityMeasure ((ρ).withDensity (fun z => ENNReal.ofReal (1 + u z))) := by
  have hac : ρ ≪ μ := by
    rw [cirLightEnergyMeasure_withDensity_price hν hr j p hp]
    exact withDensity_absolutelyContinuous _ _
  have hpos : 0 ≤ᵐ[ρ] (fun z => 1 + u z) := hac.ae_le hu
  obtain ⟨hi,hm⟩ := cirLightEnergyMeasure_integral_reference hν hr j p hp hp₀ h u hh
  have h1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) ρ := integrable_const 1
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (ofReal_integral_eq_lintegral_ofReal (h1.add hi) hpos).symm.trans ?_
  have hsum : (∫ z, 1 + u z ∂ρ) = 1 := by
    rw [integral_add h1 hi,hm,he]
    simp
  exact (congrArg ENNReal.ofReal hsum).trans ENNReal.ofReal_one

end DufetelleMath.MathematicalFinance
