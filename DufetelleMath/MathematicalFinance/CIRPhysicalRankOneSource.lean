/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxSourceTransfer
import DufetelleMath.MathematicalFinance.CIRHeavyRankForcingCompatibility
import Foundations.MeasureTheory.LpTopMultiplierContinuity

/-! The physical rank-one term as a compatible dual source. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirRankSourceNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRankSourceNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- The rank-one current of the CIR form viewed as a source in the dual
closed graph at its own energy weight. -/
noncomputable def cirPhysicalRankOneSource {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c L : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    V →L[ℝ] V →L[ℝ] ℝ :=
  cirEnergyFluxForm (cirLinearizedRankOneFlux hν hr j heavy a D c) 0
    (cirEnergyFluxTestCoordinate hν hr j heavy false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)) 0

/-- The physical local equation is obtained by adding the rank-one source
to the right-hand side of the full linearized equation. -/
theorem cirLocalSpatialForm_eq_linearized_add_rankOne {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c L σ q : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    (cirLocalSpatialForm hν hr ξ j heavy a D c L σ q : V →L[ℝ] V →L[ℝ] ℝ) =
      (cirLinearizedSpatialForm hν hr ξ j heavy a D c L σ q : V →L[ℝ] V →L[ℝ] ℝ)+
        cirPhysicalRankOneSource hν hr j heavy a D c L := by
  intro V
  let μ := cirEnergyMeasure ν rate j heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2
  let F := cirLocalHorizontalFlux hν hr j heavy a D c
  let R := cirLinearizedRankOneFlux hν hr j heavy a D c
  let X := cirEnergyFluxTestCoordinate hν hr j heavy false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  let Y := cirEnergyFluxTestCoordinate hν hr j heavy true (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ)
  let Q := (lpTopMultiplier μ 2 q).comp S
  ext u v : 2
  change ⟪F u,X v⟫_ℝ+⟪G u,Y v⟫_ℝ+(⟪Q u,S v⟫_ℝ+⟪(0 : Lp ℝ 2 μ),0⟫_ℝ) =
    ⟪F u-R u,X v⟫_ℝ+⟪G u,Y v⟫_ℝ+(⟪Q u,S v⟫_ℝ+⟪(0 : Lp ℝ 2 μ),0⟫_ℝ)+
      (⟪R u,X v⟫_ℝ+⟪(0 : Lp ℝ 2 μ),0⟫_ℝ)
  simp only [inner_sub_left,inner_zero_left,add_zero]
  ring

/-- The normalized physical rank-one coefficients of the heavy equation
act on the moments of the light state. -/
noncomputable def cirLightToHeavyPhysicalRankFlux {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j true)) :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false) →L[ℝ]
      Lp ℝ 2 (cirEnergyMeasure ν rate j true) :=
  let A := (1/2 : ℝ) • a
  let B := (ν/2) • c
  let C := D-B
  cirLightToHeavyRankForcing hν hr j (Lp.aestronglyMeasurable A) (Lp.aestronglyMeasurable B)
    (Lp.aestronglyMeasurable C) (ae_norm_le_Lp_top A) (ae_norm_le_Lp_top B) (ae_norm_le_Lp_top C)

/-- The lifted heavy physical rank-one current agrees with its light
counterpart whenever the physical coefficient representatives agree. -/
theorem cirLightToHeavyPhysicalRankFlux_agrees_on_light {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a₁ D₁ c₁ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j true))
    (a₀ D₀ c₀ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (ha : a₁ =ᵐ[cirEnergyMeasure ν rate j false] a₀)
    (hD : D₁ =ᵐ[cirEnergyMeasure ν rate j false] D₀)
    (hc : c₁ =ᵐ[cirEnergyMeasure ν rate j false] c₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    cirLightToHeavyPhysicalRankFlux hν hr j a₁ D₁ c₁ u =ᵐ[cirEnergyMeasure ν rate j false]
      cirLinearizedRankOneFlux hν hr j false a₀ D₀ c₀ u := by
  let μ₀ := cirEnergyMeasure ν rate j false
  let μ₁ := cirEnergyMeasure ν rate j true
  have hAC : μ₀ ≪ μ₁ := Measure.absolutelyContinuous_of_le (by
    dsimp only [μ₀,μ₁]
    rw [cirLightEnergyMeasure_eq_prod]
    exact cirLightMeasure_le hν hr j true)
  let A₀ := (1/2 : ℝ) • a₀
  let A₁ := (1/2 : ℝ) • a₁
  let B₀ := (ν/2) • c₀
  let B₁ := (ν/2) • c₁
  let C₀ := D₀-B₀
  let C₁ := D₁-B₁
  have hf₀ := cirRankOneHorizontalFlux_ae hν hr j false (Lp.aestronglyMeasurable A₀)
    (Lp.aestronglyMeasurable B₀) (Lp.aestronglyMeasurable C₀)
    (ae_norm_le_Lp_top A₀) (ae_norm_le_Lp_top B₀) (ae_norm_le_Lp_top C₀) u
  have hf₁ := cirLightToHeavyRankForcing_ae hν hr j (Lp.aestronglyMeasurable A₁)
    (Lp.aestronglyMeasurable B₁) (Lp.aestronglyMeasurable C₁)
    (ae_norm_le_Lp_top A₁) (ae_norm_le_Lp_top B₁) (ae_norm_le_Lp_top C₁) u
  have eA : A₁ =ᵐ[μ₀] A₀ := by
    filter_upwards [hAC.ae_eq (Lp.coeFn_smul (1/2 : ℝ) a₁), Lp.coeFn_smul (1/2 : ℝ) a₀,ha] with z h₁ h₀ hz
    change A₁ z = _ at h₁
    change A₀ z = _ at h₀
    rw [h₁,h₀,Pi.smul_apply,Pi.smul_apply,hz]
  have eB : B₁ =ᵐ[μ₀] B₀ := by
    filter_upwards [hAC.ae_eq (Lp.coeFn_smul (ν/2) c₁), Lp.coeFn_smul (ν/2) c₀,hc] with z h₁ h₀ hz
    change B₁ z = _ at h₁
    change B₀ z = _ at h₀
    rw [h₁,h₀,Pi.smul_apply,Pi.smul_apply,hz]
  have eC : C₁ =ᵐ[μ₀] C₀ := by
    filter_upwards [hAC.ae_eq (Lp.coeFn_sub D₁ B₁), Lp.coeFn_sub D₀ B₀,hD,eB] with z h₁ h₀ hd hb
    change C₁ z = _ at h₁
    change C₀ z = _ at h₀
    rw [h₁,h₀,Pi.sub_apply,Pi.sub_apply,hd,hb]
  filter_upwards [hAC.ae_eq hf₁,hf₀,eA,eB,eC] with z hz₁ hz₀ ha' hb' hc'
  change cirLightToHeavyPhysicalRankFlux hν hr j a₁ D₁ c₁ u z = _ at hz₁
  change cirLinearizedRankOneFlux hν hr j false a₀ D₀ c₀ u z = _ at hz₀
  rw [hz₁,hz₀,ha',hb',hc']

end DufetelleMath.MathematicalFinance
