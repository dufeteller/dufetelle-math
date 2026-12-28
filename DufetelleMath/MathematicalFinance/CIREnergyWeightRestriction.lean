/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredEnergyGraph
import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy

/-! Compatibility of the closed CIR graph under restriction of the weight. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- A dominated energy weight restricts all three physical jet coordinates.
The restriction carries the closure of the compact tests into the same
closure at the target weight. -/
noncomputable def cirClosedEnergyGraph_restrictMeasure (ν rate : ℝ)
    {μ τ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure τ]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ ≤ C • τ) :
    cirClosedEnergyGraph ν rate τ →L[ℝ] cirClosedEnergyGraph ν rate μ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let J := Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2) hC hμ
  let T := J.comp (cirClosedEnergyGraph ν rate τ).subtypeL
  refine T.codRestrict _ ?_
  have hClosed : IsClosed (cirClosedEnergyGraph ν rate μ : Set (Lp E 2 μ)) :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure
  intro U
  refine (denseRange_cirInteriorTestOnGraph ν rate τ).induction_on U
    (hClosed.preimage T.continuous) ?_
  intro u
  change J (cirInteriorTestJetLinearMap ν rate τ u) ∈ cirClosedEnergyGraph ν rate μ
  have hEq : J (cirInteriorTestJetLinearMap ν rate τ u) = cirInteriorTestJetLinearMap ν rate μ u := by
    have hAC := Measure.absolutelyContinuous_of_le_smul hμ
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (cirInteriorTestJetLinearMap ν rate τ u),
      hAC.ae_eq (memLp_cirEnergyJet ν rate τ u).coeFn_toLp,
      (memLp_cirEnergyJet ν rate μ u).coeFn_toLp] with z hz hi ho
    rw [hz]
    exact hi.trans ho.symm
  rw [hEq]
  exact (cirInteriorTestOnGraph ν rate μ u).property

/-- The physical graph restriction has the same square-integrable
norm cost as restriction of the underlying vector field. -/
theorem cirClosedEnergyGraph_restrictMeasure_norm_le (ν rate : ℝ)
    {μ τ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure τ]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ ≤ C • τ) (u : cirClosedEnergyGraph ν rate τ) :
    ‖cirClosedEnergyGraph_restrictMeasure ν rate hC hμ u‖ ≤ C.toReal^(1/2 : ℝ)*‖u‖ := by
  let J := Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin 3)) (p := 2) hC hμ
  change ‖J u.val‖ ≤ _
  have hJ : ‖J‖ ≤ C.toReal^(1/2 : ℝ) := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := EuclideanSpace ℝ (Fin 3)) (p := 2) hC hμ)
  exact (J.le_opNorm u.val).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))

/-- The pointwise analytic interpretation of every coordinate is preserved
almost everywhere in the smaller weight. -/
theorem cirClosedEnergyGraph_restrictMeasure_component_ae (ν rate : ℝ)
    {μ τ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure τ]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ ≤ C • τ) (i : Fin 3)
    (u : cirClosedEnergyGraph ν rate τ) :
    cirClosedEnergyGraph_component ν rate μ i (cirClosedEnergyGraph_restrictMeasure ν rate hC hμ u)
      =ᵐ[μ] cirClosedEnergyGraph_component ν rate τ i u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let J := Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2) hC hμ
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  have hAC := Measure.absolutelyContinuous_of_le_smul hμ
  change P.compLpL 2 μ (J u.val) =ᵐ[μ] P.compLpL 2 τ u.val
  filter_upwards [P.coeFn_compLpL (J u.val), hAC.ae_eq (P.coeFn_compLpL u.val),
    Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ u.val] with z h₁ h₂ hz
  rw [h₁, h₂, hz]

/-- The heavy energy state restricts to the light state without changing
its original gamma marginal. -/
theorem cirCenteredMarginal_heavy_to_light {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j true)) :
    let h : cirEnergyMeasure ν rate j false ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j true :=
      (cirLightEnergyMeasure_eq_prod ν rate j).symm ▸
        (by simpa only [one_smul] using cirLightMeasure_le hν hr j true)
    cirClosedEnergyMarginal hν hr j false
        (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top h u) =
      cirClosedEnergyMarginal hν hr j true u := by
  intro h
  let v := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top h u
  have hv := cirClosedEnergyMarginal_ae hν hr j false v
  have hu := cirClosedEnergyMarginal_ae hν hr j true u
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let S₀ (z : ℝ × ℝ) := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0 v z
  let S₁ (z : ℝ × ℝ) := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j true) 0 u z
  have hState : S₀ =ᵐ[cirEnergyMeasure ν rate j false] S₁ :=
    cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top h 0 u
  have hProd : S₀ =ᵐ[w.prod (gammaMeasure ν rate)] S₁ := by
    rw [← show cirEnergyMeasure ν rate j false = w.prod (gammaMeasure ν rate)
      from cirLightEnergyMeasure_eq_prod ν rate j]
    exact hState
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hγ := Measure.ae_ae_of_ae_prod hProd
  have hPair : (fun x => ∫ y, S₀ (x,y) ∂gammaMeasure ν rate) =ᵐ[w]
      fun x => ∫ y, S₁ (x,y) ∂gammaMeasure ν rate := by
    filter_upwards [hγ] with x hx
    exact integral_congr_ae hx
  exact Lp.ext (hv.trans (hPair.trans hu.symm))

end DufetelleMath.MathematicalFinance
