/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankFluxPriceCenters
import DufetelleMath.MathematicalFinance.CIRFullProjectedRankSource
import DufetelleMath.MathematicalFinance.CIRFluxLoadCenterTransport

/-! Projected light and heavy rank loads under changes of localization center. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k false)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate i b
local notation "V[" i "," b "]" => (cirClosedEnergyGraph ν rate μ[i,b] : Type)
local notation "B[" i "," b "]" => (Lp ℝ ⊤ μ[i,b] : Type)
local notation "H[" i "," b "]" => (Lp ℝ 2 μ[i,b] : Type)
local notation "P[" i "]" => ContinuousLinearMap.id ℝ V[i,false]-cirClosedConstantMeanLift hν hr i false
local notation "U" => cirClosedEnergyGraph_changeCenter ν₀ hr j k false
local notation "R[" b "]" => cirEnergyGraph_changeCenterDual hν hr j k b

/-- The light source of the full equation uses one physical projected
rank flux at both centers, with the appropriate transpose of the test map. -/
theorem cirFullLightProjectedRankSource_changeCenter
    (a₀ d₀ c₀ L₀ : B[j,false]) (a₁ d₁ c₁ L₁ : B[k,false])
    (ha : a₀ =ᵐ[μ[j,false]] a₁) (hd : d₀ =ᵐ[μ[j,false]] d₁) (hc : c₀ =ᵐ[μ[j,false]] c₁)
    (hL : ∀ᵐ z ∂μ[j,false], L₀ z = L₁ z+cirPriceBandScore j z.1-cirPriceBandScore k z.1) (u : V[j,false]) :
    R[false] (cirFullLightProjectedRankSource hν hr j a₀ d₀ c₀ L₀ u) =
      cirFullLightProjectedRankSource hν hr k a₁ d₁ c₁ L₁ (U u) := by
  let r₀ := cirLinearizedRankOneFlux hν hr j false a₀ d₀ c₀ (P[j] u)
  let r₁ := cirLinearizedRankOneFlux hν hr k false a₁ d₁ c₁ (P[k] (U u))
  have he : P[k] (U u) = U (P[j] u) :=
    DFunLike.congr_fun (cirClosedConstantCenter_comp_changeCenter hν hr j k false) u
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr j k false)
  have hCA := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr k j false)
  have h := hCA.ae_eq (cirLinearizedRankOneFlux_changeCenter_ae hν hr j k false a₀ d₀ c₀ a₁ d₁ c₁
    (P[j] u) (hAC.ae_eq ha) (hAC.ae_eq hd) (hAC.ae_eq hc))
  have hR : r₀ =ᵐ[μ[j,false]] r₁ := by
    change r₀ =ᵐ[μ[j,false]] cirLinearizedRankOneFlux hν hr k false a₁ d₁ c₁ (P[k] (U u))
    rw [he]
    exact h
  have hz : (fun z => (0 : B[j,false]) z) =ᵐ[μ[j,false]] (fun z => (0 : B[k,false]) z) :=
    (Lp.coeFn_zero ℝ ⊤ μ[j,false]).trans (hCA.ae_eq (Lp.coeFn_zero ℝ ⊤ μ[k,false])).symm
  have hZero : (fun z => (0 : H[j,false]) z) =ᵐ[μ[j,false]] (fun z => (0 : H[k,false]) z) :=
    (Lp.coeFn_zero ℝ 2 μ[j,false]).trans (hCA.ae_eq (Lp.coeFn_zero ℝ 2 μ[k,false])).symm
  have hF := cirPhysicalFluxPairSource_changeCenter hν hr j k false L₀ 0 L₁ 0
    (r₀,0) (r₁,0) hL hz hR hZero
  let X (i : ℝ) [IsLocallyFiniteMeasure μ[i,false]] (L : B[i,false]) :=
    cirEnergyFluxTestCoordinate hν hr i false false (Lp.aestronglyMeasurable L) (DufetelleMath.MeasureTheory.ae_norm_le_Lp_top L)
  have h₀ : cirPhysicalFluxPairSource hν hr j false L₀ 0 (r₀,0) = cirFullLightProjectedRankSource hν hr j a₀ d₀ c₀ L₀ u := by
    ext v
    change ⟪r₀,X j L₀ v⟫_ℝ + ⟪(0 : H[j,false]),_⟫_ℝ = ⟪r₀,X j L₀ v⟫_ℝ + ⟪(0 : H[j,false]),0⟫_ℝ
    simp only [inner_zero_left,add_zero]
  have h₁ : cirPhysicalFluxPairSource hν hr k false L₁ 0 (r₁,0) = cirFullLightProjectedRankSource hν hr k a₁ d₁ c₁ L₁ (U u) := by
    ext v
    change ⟪r₁,X k L₁ v⟫_ℝ + ⟪(0 : H[k,false]),_⟫_ℝ = ⟪r₁,X k L₁ v⟫_ℝ + ⟪(0 : H[k,false]),0⟫_ℝ
    simp only [inner_zero_left,add_zero]
  exact (congrArg (R[false]) h₀.symm).trans (hF.trans h₁)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k true)]

/-- The heavy load built from an entire light state obeys the heavy
transpose identity after both light and heavy center changes. -/
theorem cirFullHeavyProjectedRankSource_changeCenter
    (a₀ d₀ c₀ L₀ : B[j,true]) (a₁ d₁ c₁ L₁ : B[k,true])
    (ha : a₀ =ᵐ[μ[j,true]] a₁) (hd : d₀ =ᵐ[μ[j,true]] d₁) (hc : c₀ =ᵐ[μ[j,true]] c₁)
    (hL : ∀ᵐ z ∂μ[j,true], L₀ z = L₁ z+cirPriceBandScore j z.1-cirPriceBandScore k z.1) (u : V[j,false]) :
    R[true] (cirFullHeavyProjectedRankSource hν hr j a₀ d₀ c₀ L₀ u) =
      cirFullHeavyProjectedRankSource hν hr k a₁ d₁ c₁ L₁ (U u) := by
  let r₀ := cirLightToHeavyPhysicalRankFlux hν hr j a₀ d₀ c₀ (P[j] u)
  let r₁ := cirLightToHeavyPhysicalRankFlux hν hr k a₁ d₁ c₁ (P[k] (U u))
  have he : P[k] (U u) = U (P[j] u) :=
    DFunLike.congr_fun (cirClosedConstantCenter_comp_changeCenter hν hr j k false) u
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr j k true)
  have hCA := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr k j true)
  have h := hCA.ae_eq (cirLightToHeavyPhysicalRankFlux_changeCenter_ae hν hr j k a₀ d₀ c₀ a₁ d₁ c₁
    (P[j] u) (hAC.ae_eq ha) (hAC.ae_eq hd) (hAC.ae_eq hc))
  have hR : r₀ =ᵐ[μ[j,true]] r₁ := by
    change r₀ =ᵐ[μ[j,true]] cirLightToHeavyPhysicalRankFlux hν hr k a₁ d₁ c₁ (P[k] (U u))
    rw [he]
    exact h
  have hz : (fun z => (0 : B[j,true]) z) =ᵐ[μ[j,true]] (fun z => (0 : B[k,true]) z) :=
    (Lp.coeFn_zero ℝ ⊤ μ[j,true]).trans (hCA.ae_eq (Lp.coeFn_zero ℝ ⊤ μ[k,true])).symm
  have hZero : (fun z => (0 : H[j,true]) z) =ᵐ[μ[j,true]] (fun z => (0 : H[k,true]) z) :=
    (Lp.coeFn_zero ℝ 2 μ[j,true]).trans (hCA.ae_eq (Lp.coeFn_zero ℝ 2 μ[k,true])).symm
  have hF := cirPhysicalFluxPairSource_changeCenter hν hr j k true L₀ 0 L₁ 0
    (r₀,0) (r₁,0) hL hz hR hZero
  let X (i : ℝ) [IsLocallyFiniteMeasure μ[i,true]] (L : B[i,true]) :=
    cirEnergyFluxTestCoordinate hν hr i true false (Lp.aestronglyMeasurable L) (DufetelleMath.MeasureTheory.ae_norm_le_Lp_top L)
  have h₀ : cirPhysicalFluxPairSource hν hr j true L₀ 0 (r₀,0) = cirFullHeavyProjectedRankSource hν hr j a₀ d₀ c₀ L₀ u := by
    ext v
    change ⟪r₀,X j L₀ v⟫_ℝ + ⟪(0 : H[j,true]),_⟫_ℝ = ⟪r₀,X j L₀ v⟫_ℝ
    simp only [inner_zero_left,add_zero]
  have h₁ : cirPhysicalFluxPairSource hν hr k true L₁ 0 (r₁,0) = cirFullHeavyProjectedRankSource hν hr k a₁ d₁ c₁ L₁ (U u) := by
    ext v
    change ⟪r₁,X k L₁ v⟫_ℝ + ⟪(0 : H[k,true]),_⟫_ℝ = ⟪r₁,X k L₁ v⟫_ℝ
    simp only [inner_zero_left,add_zero]
  exact (congrArg (R[true]) h₀.symm).trans (hF.trans h₁)

end DufetelleMath.MathematicalFinance
