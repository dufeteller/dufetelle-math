/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProjectedRankLoadPriceCenters
import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank

/-! Center compatibility of the projected heavy forcing on Bochner time classes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirHeavyProjectedLoadCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyProjectedLoadCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate i b
local notation "V[" i "," b "]" => (cirClosedEnergyGraph ν rate μ[i,b] : Type)
local notation "Y[" i "," b "]" => (V[i,b] →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" i "]" => (Lp (Lp ℝ ⊤ μ[i,true]) ⊤ τ : Type)
local notation "U" => cirClosedEnergyGraph_changeCenter ν₀ hr j k false
local notation "R" => cirEnergyGraph_changeCenterDual hν hr j k true

/-- The heavy rank load constructed from the full light state is the same
physical source in every stationary localization. -/
theorem cirFullHeavyProjectedBochnerLoad_changeCenter
    (a₀ d₀ c₀ L₀ σ₀ : W[j]) (a₁ d₁ c₁ L₁ σ₁ : W[k]) (u : Lp V[j,false] 2 τ)
    (ha : ∀ᵐ t ∂τ, a₀ t =ᵐ[μ[j,true]] a₁ t)
    (hd : ∀ᵐ t ∂τ, d₀ t =ᵐ[μ[j,true]] d₁ t)
    (hc : ∀ᵐ t ∂τ, c₀ t =ᵐ[μ[j,true]] c₁ t)
    (hL : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j,true], L₀ t z = L₁ t z+cirPriceBandScore j z.1-cirPriceBandScore k z.1) :
    (R).compLpL 2 τ (cirFullHeavyProjectedBochnerLoad hν hr j a₀ d₀ c₀ L₀ σ₀ u) =
      cirFullHeavyProjectedBochnerLoad hν hr k a₁ d₁ c₁ L₁ σ₁ ((U).compLpL 2 τ u) := by
  let ū := (U).compLpL 2 τ u
  let F₀ := cirFullHeavyProjectedBochnerLoad hν hr j a₀ d₀ c₀ L₀ σ₀ u
  let F₁ := cirFullHeavyProjectedBochnerLoad hν hr k a₁ d₁ c₁ L₁ σ₁ ū
  apply Lp.ext
  filter_upwards [cirFullHeavyProjectedBochnerLoad_ae hν hr j a₀ d₀ c₀ L₀ σ₀ u,
    cirFullHeavyProjectedBochnerLoad_ae hν hr k a₁ d₁ c₁ L₁ σ₁ ū,
    (R).coeFn_compLpL F₀,(U).coeFn_compLpL u,ha,hd,hc,hL] with t h₀ h₁ hR hU ha hd hc hL
  have h₀' : F₀ t = cirFullHeavyProjectedRankSource hν hr j (a₀ t) (d₀ t) (c₀ t) (L₀ t) (u t) := h₀
  have h₁' : F₁ t = cirFullHeavyProjectedRankSource hν hr k (a₁ t) (d₁ t) (c₁ t) (L₁ t) (ū t) := h₁
  have hU' : ū t = U (u t) := hU
  change ((R).compLpL 2 τ F₀) t = F₁ t
  calc
    _ = R (F₀ t) := hR
    _ = R (cirFullHeavyProjectedRankSource hν hr j (a₀ t) (d₀ t) (c₀ t) (L₀ t) (u t)) := congrArg (R) h₀'
    _ = cirFullHeavyProjectedRankSource hν hr k (a₁ t) (d₁ t) (c₁ t) (L₁ t) (U (u t)) :=
      cirFullHeavyProjectedRankSource_changeCenter hν hr j k (a₀ t) (d₀ t) (c₀ t) (L₀ t)
        (a₁ t) (d₁ t) (c₁ t) (L₁ t) ha hd hc hL (u t)
    _ = F₁ t := (congrArg (cirFullHeavyProjectedRankSource hν hr k (a₁ t) (d₁ t) (c₁ t) (L₁ t)) hU'.symm).trans h₁'.symm

end DufetelleMath.MathematicalFinance
