/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveEquations

/-! Uniqueness for the two physical zero-trace equations. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPairedUniquenessGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPairedUniquenessGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The diagonal injectivity identifies the unique paired state solving the physical flux equations. -/
theorem cirPhysicalPairedSolve_unique (L₀ : W[false]) (a b c L₁ σ₁ : W[true])
    (E₀ : G[false] ≃L[ℝ] Y[false]) (E₁ : G[true] ≃L[ℝ] Y[true]) (F : F[true])
    (g₀ : G[false]) (g₁ : G[true])
    (h₀ : E₀ g₀ = cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 (cirBochnerFluxData_restrictHeavy hν hr j F) 0)
    (h₁ : E₁ g₁ = cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ F 0+
      cirFullHeavyProjectedBochnerLoad hν hr j a b c L₁ σ₁ g₀.val.1) :
    (g₀,g₁) = cirPhysicalPairedSolveMap hν hr j L₀ a b c L₁ σ₁ E₀ E₁ F := by
  let S := cirPhysicalPairedSolveMap hν hr j L₀ a b c L₁ σ₁ E₀ E₁ F
  have h := cirPhysicalPairedSolve_equations hν hr j L₀ a b c L₁ σ₁ E₀ E₁ F
  have he₀ : g₀ = S.1 := E₀.injective (h₀.trans h.1.symm)
  have he₁ : g₁ = S.2 := E₁.injective (h₁.trans ((congrArg (fun g : G[false] =>
    cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ F 0+
      cirFullHeavyProjectedBochnerLoad hν hr j a b c L₁ σ₁ g.val.1) he₀).trans h.2.symm))
  exact Prod.ext he₀ he₁

end DufetelleMath.MathematicalFinance
