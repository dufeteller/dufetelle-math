/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxLoadCenterTransport

/-! Change of localization center for physical Bochner flux data. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirBochnerLoadCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerLoadCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]

local notation "μ[" i "]" => cirEnergyMeasure ν rate i heavy
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "Y[" i "]" => (V[i] →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i] : Type)
local notation "W[" i "]" => (Lp B[i] ⊤ τ : Type)
local notation "H[" i "]" => (Lp ℝ 2 μ[i] : Type)
local notation "F[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "R" => cirEnergyGraph_changeCenterDual hν hr j k heavy

/-- The two normalized currents of a physical load give the same weak
forcing at both centers after transport by the test transpose. -/
theorem cirBochnerFluxLoad_changeCenter (L₀ σ₀ : W[j]) (L₁ σ₁ : W[k]) (f₀ : F[j]) (f₁ : F[k])
    (hL : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j], L₀ t z = L₁ t z+cirPriceBandScore j z.1-cirPriceBandScore k z.1)
    (hσ : ∀ᵐ t ∂τ, σ₀ t =ᵐ[μ[j]] σ₁ t)
    (hX : ∀ᵐ t ∂τ, (f₀ t).1 =ᵐ[μ[j]] (f₁ t).1)
    (hY : ∀ᵐ t ∂τ, (f₀ t).2 =ᵐ[μ[j]] (f₁ t).2) :
    (R).compLpL 2 τ (cirBochnerTranslatedFluxLoad hν hr j heavy L₀ σ₀ f₀ 0) =
      cirBochnerTranslatedFluxLoad hν hr k heavy L₁ σ₁ f₁ 0 := by
  let A₀ := cirBochnerTranslatedFluxLoad hν hr j heavy L₀ σ₀ f₀ 0
  let A₁ := cirBochnerTranslatedFluxLoad hν hr k heavy L₁ σ₁ f₁ 0
  apply Lp.ext
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j heavy L₀ σ₀ f₀ 0,
    cirBochnerTranslatedFluxLoad_ae hν hr k heavy L₁ σ₁ f₁ 0,
    (R).coeFn_compLpL A₀,hL,hσ,hX,hY] with t hp₀ hp₁ hR hLt hσt hXt hYt
  have h₀ : A₀ t = cirPhysicalFluxPairSource hν hr j heavy (L₀ t) (σ₀ t) (f₀ t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using hp₀
  have h₁ : A₁ t = cirPhysicalFluxPairSource hν hr k heavy (L₁ t) (σ₁ t) (f₁ t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using hp₁
  change ((R).compLpL 2 τ A₀ : Lp Y[k] 2 τ) t = A₁ t
  calc
    _ = R (A₀ t) := hR
    _ = R (cirPhysicalFluxPairSource hν hr j heavy (L₀ t) (σ₀ t) (f₀ t)) := congrArg R h₀
    _ = cirPhysicalFluxPairSource hν hr k heavy (L₁ t) (σ₁ t) (f₁ t) :=
      cirPhysicalFluxPairSource_changeCenter hν hr j k heavy (L₀ t) (σ₀ t) (L₁ t) (σ₁ t)
        (f₀ t) (f₁ t) hLt hσt hXt hYt
    _ = _ := h₁.symm

end DufetelleMath.MathematicalFinance
