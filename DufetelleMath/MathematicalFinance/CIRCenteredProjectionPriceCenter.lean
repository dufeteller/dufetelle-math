/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCenterEquivalence
import DufetelleMath.MathematicalFinance.CIRConstantMeanOrthogonality

/-! Gamma moments and projections under a change of CIR price center. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate i heavy
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "w[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight i)
local notation "P[" i "]" => cirClosedConstantMeanLift hν hr i heavy
local notation "M[" i "]" => cirClosedEnergyMarginal hν hr i heavy
local notation "U" => cirClosedEnergyGraph_changeCenter ν₀ hr j k heavy
local notation "γ" => gammaMeasure ν rate

private theorem ae_cirPriceBandMeasure_of_center {p : ℝ → Prop} (hp : ∀ᵐ x ∂w[j], p x) :
    ∀ᵐ x ∂w[k], p x := by
  have hm : Measurable (ENNReal.ofReal ∘ cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hv : ∀ᵐ x ∂(volume : Measure ℝ), p x := by
    filter_upwards [(ae_withDensity_iff hm).mp hp] with x hx
    apply hx
    change ENNReal.ofReal (cirPriceBandWeight j x) ≠ 0
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  exact (withDensity_absolutelyContinuous _ _).ae_le hv

omit [IsLocallyFiniteMeasure μ[k]] in
include hν hr in
private theorem ae_cirEnergyMeasure_originalGamma_at_center {p : ℝ × ℝ → Prop}
    (hp : ∀ᵐ z ∂μ[k], p z) : ∀ᵐ x ∂w[k], ∀ᵐ y ∂γ, p (x,y) := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  exact Measure.ae_ae_of_ae_prod ((Measure.absolutelyContinuous_of_le
    (cirLightMeasure_le hν hr k heavy)).ae_le hp)

/-- A factor moment has the same physical representative at both price centers. -/
theorem cirClosedEnergyFactorMoment_changeCenter_ae {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (d : Fin 3) (u : V[j]) :
    cirClosedEnergyFactorMoment hν hr k heavy hψ d (U u) =ᵐ[w[k]]
      cirClosedEnergyFactorMoment hν hr j heavy hψ d u := by
  have h := ae_cirEnergyMeasure_originalGamma_at_center hν hr k heavy
    (cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j k heavy d u)
  have h₀ := ae_cirPriceBandMeasure_of_center j k (cirClosedEnergyFactorMoment_ae hν hr j heavy hψ d u)
  filter_upwards [cirClosedEnergyFactorMoment_ae hν hr k heavy hψ d (U u),h₀,h] with x e₁ e₀ h
  exact e₁.trans ((integral_congr_ae (h.mono fun y hy => congrArg (ψ y * ·) hy)).trans e₀.symm)

/-- The factor-constant projection commutes with changing the price localization. -/
theorem cirClosedConstantMeanLift_comp_changeCenter : (P[k]).comp U = (U).comp (P[j]) := by
  ext u : 1
  apply cirClosedEnergyGraph_state_injective hν hr k heavy
  apply Lp.ext
  have h := ae_cirEnergyMeasure_originalGamma_at_center hν hr k heavy
    (cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j k heavy 0 u)
  have h₀ := ae_cirPriceBandMeasure_of_center j k (cirClosedEnergyMarginal_ae hν hr j heavy u)
  have hm : M[k] (U u) =ᵐ[w[k]] M[j] u := by
    filter_upwards [cirClosedEnergyMarginal_ae hν hr k heavy (U u),h₀,h] with x e₁ e₀ h
    exact e₁.trans ((integral_congr_ae h).trans e₀.symm)
  let σ := (γ).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let _ : IsFiniteMeasure σ := cirFactorEnergyMeasure_finite hν hr heavy
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ[k] w[k] := Measure.quasiMeasurePreserving_fst (ν := σ)
  have hLast := (Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr j k heavy)).ae_eq
    (cirClosedConstantMeanLift_state_ae hν hr j heavy u)
  exact (cirClosedConstantMeanLift_state_ae hν hr k heavy (U u)).trans
    ((hfst.ae_eq_comp hm).trans ((cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j k heavy 0
      (P[j] u)).trans hLast).symm)

/-- The projection onto the original-gamma centered component respects the same center change. -/
theorem cirClosedConstantCenter_comp_changeCenter :
    (ContinuousLinearMap.id ℝ V[k]-P[k]).comp U = (U).comp (ContinuousLinearMap.id ℝ V[j]-P[j]) := by
  rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id,cirClosedConstantMeanLift_comp_changeCenter hν hr j k heavy]

end DufetelleMath.MathematicalFinance
