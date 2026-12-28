/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalEvolutionCenterTransport
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterUniqueSolve
import DufetelleMath.MathematicalFinance.CIRBochnerLoadCenterTransport
import DufetelleMath.MathematicalFinance.CIRHeavyProjectedBochnerLoadCenters

/-! Center compatibility of the ranked heavy CIR solution. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavySolveCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavySolveCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j k : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i : ℝ) b
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "S[" i "," b "]" => cirClosedEnergyGraph_component ν rate μ[i,b] 0
local notation "V[" i "," b "]" => (cirClosedEnergyGraph ν rate μ[i,b] : Type)
local notation "J[" i "," b "]" => hilbertPivotMass S[i,b]
local notation "G[" i "," b "]" => (zeroTraceTimeGraph (μ := τ) J[i,b] 0 : Type)
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i,true] : Type)
local notation "W[" i "]" => (Lp B[i] ⊤ τ : Type)
local notation "H[" i "]" => (Lp ℝ 2 μ[i,true] : Type)
local notation "F[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "Y[" i "]" => (Lp (V[i,true] →L[ℝ] ℝ) 2 τ : Type)
local notation "Z[" b "]" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k b
local notation "R" => (cirEnergyGraph_changeCenterDual hν hr (j : ℝ) (k : ℝ) true).compLpL 2 τ

/-- The heavy solutions agree after changing center when the raw sources agree
and the light states used in the rank-one source have already been matched. -/
theorem cirHeavyRankedPhysicalSolve_changeCenter (hT : 0 ≤ T)
    (a₀ b₀ c₀ L₀ σ₀ q₀ : W[j]) (a₁ b₁ c₁ L₁ σ₁ q₁ : W[k]) (f₀ : F[j]) (f₁ : F[k])
    (u₀ : G[j,false]) (u₁ : G[k,false]) (g₀ : G[j,true]) (g₁ : G[k,true])
    (hu : Z[false] u₀ = u₁)
    (ha : ∀ᵐ t ∂τ, a₀ t =ᵐ[μ[j,true]] a₁ t) (hb : ∀ᵐ t ∂τ, b₀ t =ᵐ[μ[j,true]] b₁ t)
    (hc : ∀ᵐ t ∂τ, c₀ t =ᵐ[μ[j,true]] c₁ t) (hσ : ∀ᵐ t ∂τ, σ₀ t =ᵐ[μ[j,true]] σ₁ t)
    (hq : ∀ᵐ t ∂τ, q₀ t =ᵐ[μ[j,true]] q₁ t)
    (hL : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j,true], L₀ t z = L₁ t z+cirPriceBandScore j z.1-cirPriceBandScore k z.1)
    (hX : ∀ᵐ t ∂τ, (f₀ t).1 =ᵐ[μ[j,true]] (f₁ t).1)
    (hY : ∀ᵐ t ∂τ, (f₀ t).2 =ᵐ[μ[j,true]] (f₁ t).2) :
    let A₀ := zeroTraceEvolutionOfClass J[j,true] (cirBochnerTranslatedSpatialForm hν hr ξ j true false a₀ b₀ c₀ L₀ σ₀ q₀ 0)
    let A₁ := zeroTraceEvolutionOfClass J[k,true] (cirBochnerTranslatedSpatialForm hν hr ξ k true false a₁ b₁ c₁ L₁ σ₁ q₁ 0)
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j true L₀ σ₀ f₀ 0
    let F₁ := cirBochnerTranslatedFluxLoad hν hr k true L₁ σ₁ f₁ 0
    let R₀ := cirFullHeavyProjectedBochnerLoad hν hr j a₀ b₀ c₀ L₀ σ₀ u₀.val.1
    let R₁ := cirFullHeavyProjectedBochnerLoad hν hr k a₁ b₁ c₁ L₁ σ₁ u₁.val.1
    Function.Injective A₁ → A₀ g₀ = F₀+R₀ → A₁ g₁ = F₁+R₁ → Z[true] g₀ = g₁ := by
  intro A₀ A₁ F₀ F₁ R₀ R₁ hInj hg₀ hg₁
  have hA := cirLocalPhysicalEvolution_changeCenter hν hr ξ j k true a₀ b₀ c₀ L₀ σ₀ q₀ a₁ b₁ c₁ L₁ σ₁ q₁
    ha hb hc hσ hq hL
  have hF := cirBochnerFluxLoad_changeCenter hν hr (j : ℝ) (k : ℝ) true L₀ σ₀ L₁ σ₁ f₀ f₁ hL hσ hX hY
  have hR₀ := cirFullHeavyProjectedBochnerLoad_changeCenter hν hr (j : ℝ) (k : ℝ)
    a₀ b₀ c₀ L₀ σ₀ a₁ b₁ c₁ L₁ σ₁ u₀.val.1 ha hb hc hL
  have hU : (cirClosedEnergyGraph_changeCenter ν₀ hr (j : ℝ) (k : ℝ) false).compLpL 2 τ u₀.val.1 = u₁.val.1 :=
    congrArg (fun u : G[k,false] => u.val.1) hu
  have hR : R R₀ = R₁ := hR₀.trans
    (congrArg (cirFullHeavyProjectedBochnerLoad hν hr k a₁ b₁ c₁ L₁ σ₁) hU)
  have he : R (F₀+R₀) = F₁+R₁ := (map_add R F₀ R₀).trans (congrArg₂ (·+·) hF hR)
  have h := cirTimeGraph_changeCenter_of_unique_solve hν hr j k true hT A₀ A₁ hA hInj (F₀+R₀) (F₁+R₁) he g₀ g₁ hg₀ hg₁
  exact h.1

end DufetelleMath.MathematicalFinance
