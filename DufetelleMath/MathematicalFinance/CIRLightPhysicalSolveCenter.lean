/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRFullLightEvolutionPriceCenters
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterUniqueSolve
import DufetelleMath.MathematicalFinance.CIRBochnerLoadCenterTransport

/-! Center compatibility of the complete light CIR solution with a physical flux input. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightSolveCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightSolveCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j k : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]

local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ[i] 0
local notation "J[" i "]" => hilbertPivotMass S[i]
local notation "G[" i "]" => (zeroTraceTimeGraph (μ := τ) J[i] 0 : Type)
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i] : Type)
local notation "W[" i "]" => (Lp B[i] ⊤ τ : Type)
local notation "H[" i "]" => (Lp ℝ 2 μ[i] : Type)
local notation "F[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "Z" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k false

/-- The full light solutions from matching physical coefficient and flux
representatives agree after changing the price localization center. -/
theorem cirFullLightPhysicalSolve_changeCenter (hT : 0 ≤ T)
    (a₀ b₀ c₀ L₀ q₀ : W[j]) (a₁ b₁ c₁ L₁ q₁ : W[k]) (f₀ : F[j]) (f₁ : F[k])
    (g₀ : G[j]) (g₁ : G[k])
    (ha : ∀ᵐ t ∂τ, a₀ t =ᵐ[μ[j]] a₁ t) (hb : ∀ᵐ t ∂τ, b₀ t =ᵐ[μ[j]] b₁ t)
    (hc : ∀ᵐ t ∂τ, c₀ t =ᵐ[μ[j]] c₁ t) (hq : ∀ᵐ t ∂τ, q₀ t =ᵐ[μ[j]] q₁ t)
    (hL : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j], L₀ t z = L₁ t z+cirPriceBandScore j z.1-cirPriceBandScore k z.1)
    (hX : ∀ᵐ t ∂τ, (f₀ t).1 =ᵐ[μ[j]] (f₁ t).1) (hY : ∀ᵐ t ∂τ, (f₀ t).2 =ᵐ[μ[j]] (f₁ t).2) :
    let A₀ := cirFullLightEvolution hν hr ξ j a₀ b₀ c₀ L₀ q₀
    let A₁ := cirFullLightEvolution hν hr ξ k a₁ b₁ c₁ L₁ q₁
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 f₀ 0
    let F₁ := cirBochnerTranslatedFluxLoad hν hr k false L₁ 0 f₁ 0
    Function.Injective A₁ → A₀ g₀ = F₀ → A₁ g₁ = F₁ → Z g₀ = g₁ := by
  intro A₀ A₁ F₀ F₁ hInj hg₀ hg₁
  have hA := cirFullLightEvolution_changeCenter hν hr ξ j k a₀ b₀ c₀ L₀ q₀ a₁ b₁ c₁ L₁ q₁ ha hb hc hq hL
  have hσ : ∀ᵐ t ∂τ, (0 : W[j]) t =ᵐ[μ[j]] (0 : W[k]) t := by
    filter_upwards [Lp.coeFn_zero B[j] ⊤ τ,Lp.coeFn_zero B[k] ⊤ τ] with t h₀ h₁
    rw [show (0 : W[j]) t = 0 from h₀,show (0 : W[k]) t = 0 from h₁]
    exact (Lp.coeFn_zero ℝ ⊤ μ[j]).trans
      ((Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le (lt_trans zero_lt_one hν) hr k j false)).ae_eq
        (Lp.coeFn_zero ℝ ⊤ μ[k])).symm
  have hF := cirBochnerFluxLoad_changeCenter hν hr (j : ℝ) (k : ℝ) false L₀ 0 L₁ 0 f₀ f₁ hL hσ hX hY
  have h := cirTimeGraph_changeCenter_of_unique_solve hν hr j k false hT A₀ A₁ hA hInj F₀ F₁ hF g₀ g₁ hg₀ hg₁
  exact h.1

end DufetelleMath.MathematicalFinance
