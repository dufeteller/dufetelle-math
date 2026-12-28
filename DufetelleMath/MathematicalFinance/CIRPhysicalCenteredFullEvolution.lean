/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredFormConstantTest
import DufetelleMath.MathematicalFinance.CIRCenteredEvolutionFullExtension

/-! Extension of the physical stationary centered CIR evolution. -/

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalExtensionNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalExtensionNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- For the physical light stationary coefficients, the centered evolution
extends to the full linearized equation with the projected test source. -/
theorem cirPhysicalLightCenteredEvolution_extendsToFull {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : ℝ → Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (a₀ D₀ c₀ L₀ q₀ : ℝ → ℝ → ℝ) :
    let μ := volume.restrict (Ioc 0 T)
    let w := cirEnergyMeasure ν rate j false
    let A (t : ℝ) := cirLinearizedSpatialForm hν hr ξ j false (a t) (D t) (c t) (L t) 0 (q t)
    let B (t : ℝ) := cirCenteredSpatialRestriction hν hr j false (A t)
    let J := hilbertPivotMass (cirClosedEnergyGraph_component ν rate w 0)
    ∀ (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
      (C₀ C₁ : ℝ≥0) (hC₀ : ∀ᵐ t ∂μ, ‖A t‖ ≤ C₀) (hC₁ : ∀ᵐ t ∂μ, ‖B t‖ ≤ C₁),
      (∀ᵐ t ∂μ,
        (a t =ᵐ[w] fun z => a₀ t z.1) ∧ (D t =ᵐ[w] fun z => D₀ t z.1) ∧
        (c t =ᵐ[w] fun z => c₀ t z.1) ∧ (L t =ᵐ[w] fun z => L₀ t z.1) ∧ (q t =ᵐ[w] fun z => q₀ t z.1)) →
      ∀ g : cirCenteredZeroTraceEnergyGraph hν hr j T false,
        zeroTraceEvolutionOperator J A hA C₀ hC₀ (cirLightCenteredEvolutionGraphLift hν hr j g) =
          (cirLightCenteredSourceLift hν hr j).compLpL 2 μ
            (cirCenteredEvolutionOperator hν hr j T false B hB C₁ hC₁ g) := by
  intro μ w A B J hA hB C₀ C₁ hC₀ hC₁ hCoef g
  have hV : ∀ᵐ t ∂μ, ∀ (u : cirCenteredGraphSubmodule hν hr j false) (v : cirClosedEnergyGraph ν rate w),
      A t u.val (cirClosedConstantMeanLift hν hr j false v) = 0 := by
    filter_upwards [hCoef] with t ht
    obtain ⟨ha,hD,hc,hL,hq⟩ := ht
    intro u v
    exact cirLinearizedSpatialForm_light_constantTest_zero hν hr ξ j (a t) (D t) (c t) (L t) (q t)
      (a₀ t) (D₀ t) (c₀ t) (L₀ t) (q₀ t) ha hD hc hL hq u.val v u.prop
  exact cirLightCenteredEvolution_extendsToFull hν hr j A hA C₀ C₁ hC₀ hV g hB hC₁

end DufetelleMath.MathematicalFinance
