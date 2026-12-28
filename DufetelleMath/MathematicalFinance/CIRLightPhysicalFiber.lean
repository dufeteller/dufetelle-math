/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityReference
import DufetelleMath.MathematicalFinance.CIRNormalizedGammaMoments
import DufetelleMath.MathematicalFinance.CIRPhysicalFiberIdentity
import DufetelleMath.MathematicalFinance.CIRMarketCoefficientIntegrals

/-! Marginal and variance identities of a noncentered physical density. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "γ" => gammaMeasure ν rate
local notation "μ" => cirEnergyMeasure ν rate j false
include hν hr

/-- The gamma pairings of the perturbation recover the actual zeroth
and first normalized moments, with the constant term included. -/
theorem cirLightPhysicalFiber_moments (u : Lp ℝ 2 μ) (m k : ℝ → ℝ)
    (hm : ∀ᵐ x : ℝ, m x = ∫ y, (1 : ℝ) * u (x,y) ∂γ)
    (hk : ∀ᵐ x : ℝ, k x = ∫ y, (rate*y/ν) * u (x,y) ∂γ) :
    ∀ᵐ x : ℝ, (∫ y, 1 + u (x,y) ∂γ) = 1 + m x ∧
      (∫ y, (rate*y/ν) * (1 + u (x,y)) ∂γ) = 1 + k x := by
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let b (y : ℝ) := rate*y/ν
  have eb : b = fun y : ℝ => y/(ν/rate) := by
    funext y
    simp only [b,div_div_eq_mul_div,mul_comm]
  have hb : MemLp b 2 γ ∧ (∫ y, b y ∂γ) = 1 := by
    rw [eb]
    have h := cirGammaNormalizedWeight_moments hν hr
    exact ⟨h.1,h.2.1⟩
  let W := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  have hac : volume ≪ W := withDensity_absolutelyContinuous'
    (continuous_cirPriceBandWeight j).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (cirPriceBandWeight_pos j z)).ne')
  have hu : MemLp (fun z => u z) 2 (W.prod γ) := by
    change MemLp _ _ ((volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)).prod γ)
    rw [← cirLightEnergyMeasure_eq_prod]
    exact Lp.memLp u
  filter_upwards [hac.ae_le hu.integrable_sq.prod_right_ae,hm,hk] with x hx hm' hk'
  have hv : MemLp (fun y => u (x,y)) 2 γ :=
    (memLp_two_iff_integrable_sq
      ((Lp.stronglyMeasurable u).measurable.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx
  constructor
  · rw [integral_add (integrable_const 1) (hv.integrable (by norm_num)),hm']
    simp
  have he (y : ℝ) : rate*y/ν * (1 + u (x,y)) = b y + b y * u (x,y) := by
    rw [mul_add,mul_one]
  simp_rw [he]
  exact (integral_add (hb.1.integrable (by norm_num)) (hb.1.integrable_mul hv)).trans
    (congrArg₂ (· + ·) hb.2 hk'.symm)

theorem isProbabilityMeasure_cirPriceOfReference {p : ℝ → ℝ}
    (hp : IsCIRProbabilityReference ν rate p) :
    IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ p)) := by
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let P := volume.withDensity (ENNReal.ofReal ∘ p)
  have he := hp.2.2.measure_univ
  change P.prod γ univ = 1 at he
  rw [← univ_prod_univ,Measure.prod_prod,show γ univ = 1 from measure_univ,mul_one] at he
  exact ⟨he⟩

end DufetelleMath.MathematicalFinance
