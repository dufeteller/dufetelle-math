/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalRankOneSource

/-! Agreement of the physical rank-one dual source across CIR weights. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- Use the light physical state to supply the rank-one dual source for
the local heavy evolution. -/
noncomputable def cirLightToHeavyPhysicalRankSource {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a D c L : Lp ℝ ⊤ (cirEnergyMeasure ν rate j true)) :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j true) →L[ℝ] ℝ :=
  let μ := cirEnergyMeasure ν rate j true
  let X := cirEnergyFluxTestCoordinate hν hr j true false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  let V := ↥(cirClosedEnergyGraph ν rate μ)
  let H := ↥(Lp ℝ 2 μ)
  let P := (ContinuousLinearMap.compL ℝ V H ℝ).flip X
  (P.comp (innerSL ℝ)).comp (cirLightToHeavyPhysicalRankFlux hν hr j a D c)

/-- The known rank-one source computed from a light state is compatible
with the source in its light local equation on every divided test. -/
theorem cirLightToHeavyPhysicalRankSource_dividedTest {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a₁ D₁ c₁ L₁ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j true))
    (a₀ D₀ c₀ L₀ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (ha : a₁ =ᵐ[cirEnergyMeasure ν rate j false] a₀)
    (hD : D₁ =ᵐ[cirEnergyMeasure ν rate j false] D₀)
    (hc : c₁ =ᵐ[cirEnergyMeasure ν rate j false] c₀)
    (hL : L₁ =ᵐ[cirEnergyMeasure ν rate j false] L₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) (v : cirInteriorTests) :
    cirLightToHeavyPhysicalRankSource hν hr j a₁ D₁ c₁ L₁ u
        (cirInteriorTestOnGraph ν rate (cirEnergyMeasure ν rate j true) (cirHeavyDividedInteriorTest v)) =
      cirPhysicalRankOneSource hν hr j false a₀ D₀ c₀ L₀ u
        (cirInteriorTestOnGraph ν rate (cirEnergyMeasure ν rate j false) v) := by
  let μ₀ := cirEnergyMeasure ν rate j false
  let μ₁ := cirEnergyMeasure ν rate j true
  let F₀ := cirLinearizedRankOneFlux hν hr j false a₀ D₀ c₀ u
  let F₁ := cirLightToHeavyPhysicalRankFlux hν hr j a₁ D₁ c₁ u
  let G₀ : Lp ℝ 2 μ₀ := 0
  let G₁ : Lp ℝ 2 μ₁ := 0
  let σ₁ (z : ℝ × ℝ) := (1+z.2)⁻¹
  let X₀ := cirEnergyFluxTestCoordinate hν hr j false false (Lp.aestronglyMeasurable L₀) (ae_norm_le_Lp_top L₀)
  let X₁ := cirEnergyFluxTestCoordinate hν hr j true false (Lp.aestronglyMeasurable L₁) (ae_norm_le_Lp_top L₁)
  let v₀ := cirInteriorTestOnGraph ν rate μ₀ v
  let v₁ := cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v)
  have hAC : μ₀ ≪ μ₁ := Measure.absolutelyContinuous_of_le (by
    dsimp only [μ₀,μ₁]
    rw [cirLightEnergyMeasure_eq_prod]
    exact cirLightMeasure_le hν hr j true)
  have hG : G₁ =ᵐ[μ₀] G₀ := (hAC.ae_eq (Lp.coeFn_zero ℝ 2 μ₁)).trans (Lp.coeFn_zero ℝ 2 μ₀).symm
  have hm : Measurable σ₁ := by fun_prop
  have hs : ∀ᵐ z ∂μ₁, ‖σ₁ z‖ ≤ 1 := by
    filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j true] with z hz
    change ‖(1+z.2)⁻¹‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith)
  have he := cirFluxFunctional_heavy_light_pairing hν hr j F₀ G₀ F₁ G₁
    (Lp.aestronglyMeasurable L₀) (Lp.aestronglyMeasurable L₁) hm.aestronglyMeasurable
    (ae_norm_le_Lp_top L₀) (ae_norm_le_Lp_top L₁) hs
    (cirLightToHeavyPhysicalRankFlux_agrees_on_light hν hr j a₁ D₁ c₁ a₀ D₀ c₀ ha hD hc u)
    hG hL (ae_of_all _ fun _ => rfl) v
  change ⟪F₁, X₁ v₁⟫_ℝ = ⟪F₀, X₀ v₀⟫_ℝ+⟪(0 : Lp ℝ 2 μ₀),0⟫_ℝ
  change ⟪F₁, X₁ v₁⟫_ℝ + ⟪G₁, _⟫_ℝ = ⟪F₀,X₀ v₀⟫_ℝ + ⟪G₀, _⟫_ℝ at he
  simpa only [G₀,G₁,inner_zero_left,add_zero] using he

end DufetelleMath.MathematicalFinance
