/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightPhysicalFiber

/-! Fiber integral for the actual joint variance under a perturbed density. -/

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

/-- The extra contribution uses the total density, at a fixed date.
Horizontal derivatives are unnecessary for this integral identity. -/
theorem cirLightPhysicalFiber_marked (u : Lp ℝ 2 μ) (m k l : ℝ → ℝ) (e : ℝ × ℝ → ℝ)
    (he : Measurable e) {C : ℝ} (hbnd : ∀ z, |e z| ≤ C)
    (hm : ∀ᵐ x : ℝ, m x = ∫ y, (1 : ℝ) * u (x,y) ∂γ)
    (hk : ∀ᵐ x : ℝ, k x = ∫ y, (rate*y/ν) * u (x,y) ∂γ)
    (hl : ∀ᵐ x : ℝ, l x = ∫ y, (rate*y/ν) * e (x,y) * (1 + u (x,y)) ∂γ) :
    ∀ᵐ x : ℝ, (∫ y, 1 + u (x,y) ∂γ) = 1 + m x ∧
      (∫ y, (rate*y/ν) * (1 + e (x,y)) * (1 + u (x,y)) ∂γ) = 1 + (k x + l x) := by
  have hbase := cirLightPhysicalFiber_moments hν hr j u m k hm hk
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
  filter_upwards [hac.ae_le hu.integrable_sq.prod_right_ae,hbase,hl] with x hx hx₀ hl₀
  have hv : MemLp (fun y => u (x,y)) 2 γ :=
    (memLp_two_iff_integrable_sq
      ((Lp.stronglyMeasurable u).measurable.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx
  have hi : Integrable (fun y => (rate*y/ν) * (1 + u (x,y))) γ :=
    hb.1.integrable_mul ((memLp_const (1 : ℝ)).add hv)
  have hi' : Integrable (fun y => e (x,y) * ((rate*y/ν) * (1 + u (x,y)))) γ :=
    hi.bdd_mul (c := C) (he.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hbnd (x,y)))
  have heq (y : ℝ) : (rate*y/ν) * (1 + e (x,y)) * (1 + u (x,y)) =
      (rate*y/ν) * (1 + u (x,y)) + e (x,y) * ((rate*y/ν) * (1 + u (x,y))) := by ring
  refine ⟨hx₀.1,?_⟩
  simp_rw [heq]
  rw [integral_add hi hi',hx₀.2,add_assoc,hl₀]
  refine congrArg (fun z => 1 + (k x + z)) (integral_congr_ae (ae_of_all _ fun y => ?_))
  ring

end DufetelleMath.MathematicalFinance
