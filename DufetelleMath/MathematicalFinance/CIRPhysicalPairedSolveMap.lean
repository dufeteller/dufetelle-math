/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProjectedBochnerLoadMap
import DufetelleMath.MathematicalFinance.CIRFluxWeightRestriction
import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Bounded linear solution on both stationary CIR weights at a fixed price center. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalPairedSolveGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalPairedSolveGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[b] 0)
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "U[" b "]" => (Lp V[b] 2 τ : Type)
local notation "W[" b "]" => (Lp (Lp ℝ ⊤ μ[b]) ⊤ τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)
local notation "Y[" b "]" => (Lp (V[b] →L[ℝ] ℝ) 2 τ : Type)

/-- Observe the state coordinate of the full light zero-initial graph. -/
private noncomputable def cirFullLightTimeGraphState : G[false] →L[ℝ] U[false] :=
  (ContinuousLinearMap.fst ℝ U[false] Y[false]).comp (zeroTraceTimeGraph (μ := τ) J[false] 0).subtypeL

/-- At fixed coefficients the two-weight solution map is linear. The
light inverse acts on the restricted raw flux and the heavy local inverse
acts on the raw heavy flux plus the projected rank from that light solution. -/
noncomputable def cirPhysicalPairedSolveMap (L₀ : W[false]) (a b c L₁ σ₁ : W[true])
    (E₀ : G[false] ≃L[ℝ] Y[false]) (E₁ : G[true] ≃L[ℝ] Y[true]) : F[true] →L[ℝ] G[false] × G[true] :=
  let F₀ := (cirBochnerTranslatedFluxLoadMap hν hr j false L₀ 0 0).comp (cirBochnerFluxData_restrictHeavy hν hr j)
  let F₁ := cirBochnerTranslatedFluxLoadMap hν hr j true L₁ σ₁ 0
  let S₀ := E₀.symm.toContinuousLinearMap.comp F₀
  let R := (cirFullHeavyProjectedBochnerLoadMap hν hr j a b c L₁ σ₁).comp (cirFullLightTimeGraphState (ν := ν) (rate := rate) j)
  S₀.prod (E₁.symm.toContinuousLinearMap.comp (F₁+R.comp S₀))

/-- Both coordinates of the paired solution have the physical weak loads,
with the rank correction computed on the full light time graph. -/
theorem cirPhysicalPairedSolveMap_apply (L₀ : W[false]) (a b c L₁ σ₁ : W[true])
    (E₀ : G[false] ≃L[ℝ] Y[false]) (E₁ : G[true] ≃L[ℝ] Y[true]) (F : F[true]) :
    let g₀ := E₀.symm (cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 (cirBochnerFluxData_restrictHeavy hν hr j F) 0)
    let g₁ := E₁.symm (cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ F 0+
      cirFullHeavyProjectedBochnerLoad hν hr j a b c L₁ σ₁ g₀.val.1)
    cirPhysicalPairedSolveMap hν hr j L₀ a b c L₁ σ₁ E₀ E₁ F = (g₀,g₁) := rfl

end DufetelleMath.MathematicalFinance
