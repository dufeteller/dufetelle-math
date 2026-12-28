/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalTraceIntegral
import DufetelleMath.MathematicalFinance.CIRRegularReference
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! Terminal integration in the central light band, including signed pivot data. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "Z" => (ℝ × ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "j₀" => ((0 : ℤ) : ℝ)
local notation "μ" => cirEnergyMeasure ν rate j₀ false
local notation "H" => (Lp ℝ 2 μ : Type)

/-- Action of terminal integration on every relative density in the pivot. -/
def RepresentsCIRLightTerminal (p : ℝ → ℝ) (ℓ : H →L[ℝ] ℝ) : Prop :=
  ∀ v : H, Integrable (fun z => v z) (cirPriceGammaLaw ν rate p) ∧
    ℓ v = ∫ z, v z ∂cirPriceGammaLaw ν rate p

include hν hr in
/-- Unit initial density and terminal observations with a common norm
bound, even for a moving product reference. -/
theorem IsCIRRegularReference.lightTerminal {p : ℝ → ℝ → ℝ}
    (hp : IsCIRRegularReference ν rate T p) :
    ∃ (e : H) (B : ℝ), (∀ᵐ z ∂μ, e z = 1) ∧ 0 ≤ B ∧
      ∀ t : Θ, ∃ ℓ : H →L[ℝ] ℝ, ‖ℓ‖ ≤ B ∧ RepresentsCIRLightTerminal (p t.val) ℓ := by
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr j₀ false
  have h₁ : MemLp (fun _ : Z => (1 : ℝ)) 2 μ := memLp_const 1
  let e : H := h₁.toLp _
  obtain ⟨B,hB,hb⟩ := hp.2.2.2
  refine ⟨e,B*‖e‖,h₁.coeFn_toLp,mul_nonneg hB (norm_nonneg _),?_⟩
  intro t
  let f (z : Z) := p t.val z.1 / cirPriceBandWeight j₀ z.1
  have hf : Measurable f := ((hp.1 t).1.comp measurable_fst).div
    ((continuous_cirPriceBandWeight j₀).measurable.comp measurable_fst)
  have h₀ (z : Z) : 0 ≤ f z := div_nonneg ((hp.1 t).2.1 z.1) (cirPriceBandWeight_pos j₀ z.1).le
  have hfB : ∀ᵐ z ∂μ, ‖f z‖ ≤ B := ae_of_all _ fun z => by
    simpa only [f,Int.cast_zero] using hb t z.1
  let A : H →L[ℝ] H := boundedRealLpMultiplier hf.aestronglyMeasurable hfB
  let u : H := A e
  have hu : ∀ᵐ z ∂μ, u z = f z := by
    filter_upwards [boundedRealLpMultiplier_ae hf.aestronglyMeasurable hfB e,h₁.coeFn_toLp] with z hz h
    exact hz.trans ((congrArg (f z * ·) h).trans (mul_one _))
  refine ⟨innerSL ℝ u,?_,?_⟩
  · rw [innerSL_apply_norm]
    exact (A.le_opNorm e).trans (mul_le_mul_of_nonneg_right
      (norm_boundedRealLpMultiplier_le hf.aestronglyMeasurable hB hfB) (norm_nonneg _))
  intro v
  have hd : ∀ᵐ z ∂μ, (ENNReal.ofReal ∘ f) z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => u z * v z) =ᵐ[μ] (fun z => ((ENNReal.ofReal ∘ f) z).toReal • v z) := by
    filter_upwards [hu] with z hz
    rw [hz,Function.comp_apply,ENNReal.toReal_ofReal (h₀ z),smul_eq_mul]
  rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr j₀ _ (hp.1 t).1]
  refine ⟨(integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal hd).mpr
    (((Lp.memLp u).integrable_mul (Lp.memLp v)).congr he),?_⟩
  change ⟪u,v⟫_ℝ = _
  rw [L2.inner_def,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal hd]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  exact (Real.inner_apply _ _).trans hz

include hν hr in
/-- A signed Borel mark evaluated against any positive relative density. -/
theorem RepresentsCIRLightTerminal.mark {p : ℝ → ℝ} (hp : IsCIRProbabilityReference ν rate p)
    {ℓ : H →L[ℝ] ℝ} (hl : RepresentsCIRLightTerminal p ℓ)
    {φ : Z → ℝ} {M : ℝ} (hm : Measurable φ) (hb : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M)
    {v : H} (hv : ∀ᵐ z ∂μ, 0 ≤ v z) :
    ℓ (boundedRealLpMultiplier hm.aestronglyMeasurable hb v) =
      ∫ z, φ z ∂(cirPriceGammaLaw ν rate p).withDensity (fun z => ENNReal.ofReal (v z)) := by
  have hac : cirPriceGammaLaw ν rate p ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr j₀ _ hp.1]
    exact withDensity_absolutelyContinuous _ _
  refine (hl _).2.trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul
    (Lp.stronglyMeasurable v).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply hac.ae_le
  filter_upwards [hv,boundedRealLpMultiplier_ae hm.aestronglyMeasurable hb v] with z hz hvz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul,mul_comm]
  exact hvz

end DufetelleMath.MathematicalFinance
