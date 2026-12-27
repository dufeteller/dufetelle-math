/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyWeakTestWeight
import Foundations.Analysis.FixedPivotEmbedding

/-! Compatibility of the time mass pairings with divided spatial tests. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The heavy pivot pairs a state with the divided test exactly as the
light pivot pairs its restriction with the original compact test. -/
theorem cirHeavyPivotMass_dividedTest {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j true)) (v : cirInteriorTests) :
    let μ₁ := cirEnergyMeasure ν rate j true
    let μ₀ := cirEnergyMeasure ν rate j false
    let h : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by
      dsimp only [μ₀, μ₁]
      rw [cirLightEnergyMeasure_eq_prod, one_smul]
      exact cirLightMeasure_le hν hr j true
    let L := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top h
    hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₁ 0) u
        (cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v)) =
      hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₀ 0) (L u)
        (cirInteriorTestOnGraph ν rate μ₀ v) := by
  intro μ₁ μ₀ h L
  let S₁ := cirClosedEnergyGraph_component ν rate μ₁ 0
  let S₀ := cirClosedEnergyGraph_component ν rate μ₀ 0
  let v₁ := cirHeavyDividedInteriorTest v
  let j₁ := cirInteriorTestOnGraph ν rate μ₁ v₁
  let j₀ := cirInteriorTestOnGraph ν rate μ₀ v
  have hS₁ : S₁ j₁ =ᵐ[μ₁] fun z => v.val z/(1+z.2) := by
    have h₁ := cirClosedEnergyGraph_component_on_test ν rate μ₁ 0 v₁
    apply h₁.mono
    intro z hz
    change S₁ j₁ z = (cirEnergyJet ν rate v₁.val z) 0 at hz
    exact hz.trans rfl
  have hS₀ : S₀ j₀ =ᵐ[μ₀] v.val := by
    have h₀ := cirClosedEnergyGraph_component_on_test ν rate μ₀ 0 v
    exact h₀.mono fun z hz => by
      change S₀ j₀ z = (cirEnergyJet ν rate v.val z) 0 at hz
      exact hz.trans rfl
  have hL : S₀ (L u) =ᵐ[μ₀] S₁ u :=
    cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top h 0 u
  let f (z : ℝ × ℝ) := S₁ u z*v.val z
  rw [hilbertPivotMass_apply, hilbertPivotMass_apply, L2.inner_def, L2.inner_def]
  change (∫ z, ⟪S₁ u z, S₁ j₁ z⟫_ℝ ∂μ₁) = ∫ z, ⟪S₀ (L u) z,S₀ j₀ z⟫_ℝ ∂μ₀
  calc
    _ = ∫ z, f z/(1+z.2) ∂μ₁ := by
      apply integral_congr_ae
      filter_upwards [hS₁] with z hz
      rw [Real.inner_apply, hz]
      dsimp only [f]
      ring
    _ = ∫ z, f z ∂μ₀ := cirHeavyEnergy_integral_div_weight hν hr j f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hL,hS₀] with z hz hv
      rw [Real.inner_apply, hz, hv]

end DufetelleMath.MathematicalFinance
