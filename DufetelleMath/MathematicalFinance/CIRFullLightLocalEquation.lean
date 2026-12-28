/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank
import DufetelleMath.MathematicalFinance.CIRBochnerLoadWeightAgreement
import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalEvolution

/-! Lift a complete light CIR solution, including its nonzero scalar marginal, to the heavy weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyFromFullGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyFromFullGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" b "]" => (Lp B[b] ⊤ τ : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate μ[b] 0
local notation "J[" b "]" => hilbertPivotMass S[b]
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "Yt[" b "]" => (Lp Y[b] 2 τ : Type)
local notation "U[" b "]" => (Lp V[b] 2 τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)

/-- The full light equation is exactly the local light equation with its
projected rank correction added to the right-hand side. -/
theorem cirFullLightEvolution_eq_local_add_projectedRank
    (a₀ b₀ c₀ L₀ q₀ : W[false]) (g₀ : G[false]) :
    let A₀ := cirFullLinearizedBochnerSpatialForm hν hr ξ j a₀ b₀ c₀ L₀ q₀
    let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a₀ b₀ c₀ L₀ 0 q₀ 0
    let R₀ := cirFullLightProjectedBochnerRank hν hr j ξ a₀ b₀ c₀ L₀ q₀
    let M := lpTopOperatorFamily (X := V[false]) («Y» := Y[false]) τ 2
    zeroTraceEvolutionOfClass J[false] B₀ g₀ =
      zeroTraceEvolutionOfClass J[false] A₀ g₀+(M R₀) g₀.val.1 := by
  intro A₀ B₀ R₀ M
  have hSum : A₀+R₀ = B₀ := by change A₀+(B₀-A₀) = B₀; abel
  have he := DFunLike.congr_fun ((map_add M A₀ R₀).symm.trans (congrArg M hSum)) g₀.val.1
  change (M A₀) g₀.val.1+(M R₀) g₀.val.1 = M B₀ g₀.val.1 at he
  change g₀.val.2+(M B₀) g₀.val.1 = (g₀.val.2+(M A₀) g₀.val.1)+(M R₀) g₀.val.1
  calc
    _ = g₀.val.2+((M A₀) g₀.val.1+(M R₀) g₀.val.1) := congrArg (fun y : Yt[false] => g₀.val.2+y) he.symm
    _ = _ := (add_assoc _ _ _).symm

end DufetelleMath.MathematicalFinance
