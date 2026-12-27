/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalMarginalSpatialForm
import DufetelleMath.MathematicalFinance.CIRHeavyRankSourcePairing

/-! The complete stationary light form has a rank source only on the centered state. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirFullProjectedRankGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullProjectedRankGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "C" => ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false

/-- The nonlocal forcing of the full light equation is computed after
subtracting the scalar marginal lift from its input state. -/
noncomputable def cirFullLightProjectedRankSource (a b c L : B[false]) : V[false] →L[ℝ] Y[false] :=
  (cirPhysicalRankOneSource hν hr j false a b c L).comp C

/-- Adding the projected rank load to the full operator leaves the
physical local form on every state, including noncentered states. -/
theorem cirFullLinearizedSpatialForm_add_projectedRank_eq_local (ξ : ℝ) (a b c L q : B[false]) :
    cirFullLinearizedSpatialForm hν hr j ξ a b c L q + cirFullLightProjectedRankSource hν hr j a b c L =
      cirLocalSpatialForm hν hr ξ j false a b c L 0 q := by
  let P := cirClosedConstantMeanLift hν hr j false
  let A := cirLocalSpatialForm hν hr ξ j false a b c L 0 q
  let B := cirLinearizedSpatialForm hν hr ξ j false a b c L 0 q
  let R := cirPhysicalRankOneSource hν hr j false a b c L
  have he : B+R = A := (cirLocalSpatialForm_eq_linearized_add_rankOne hν hr ξ j false a b c L 0 q).symm
  change (B.comp C+A.comp P)+R.comp C = A
  calc
    _ = (B+R).comp C+A.comp P := by rw [ContinuousLinearMap.add_comp]; abel
    _ = A.comp (C+P) := by rw [he,ContinuousLinearMap.comp_add]
    _ = _ := by change A.comp (ContinuousLinearMap.id ℝ V[false]-P+P) = A; rw [sub_add_cancel,ContinuousLinearMap.comp_id]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- The heavy rank load is the transfer of the centered part of the full
light state and uses the heavy test weight. -/
noncomputable def cirFullHeavyProjectedRankSource (a b c L : B[true]) : V[false] →L[ℝ] Y[true] :=
  (cirLightToHeavyPhysicalRankSource hν hr j a b c L).comp C

/-- The projected nonlocal correction from a full light solution agrees
on the original light test and its divided heavy lift. -/
theorem cirFullProjectedRankSource_weight_agreement (a₀ b₀ c₀ L₀ : B[false]) (a₁ b₁ c₁ L₁ : B[true])
    (ha : a₁ =ᵐ[μ[false]] a₀) (hb : b₁ =ᵐ[μ[false]] b₀) (hc : c₁ =ᵐ[μ[false]] c₀) (hL : L₁ =ᵐ[μ[false]] L₀)
    (u : V[false]) (v : cirInteriorTests) :
    cirFullHeavyProjectedRankSource hν hr j a₁ b₁ c₁ L₁ u (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) =
      cirFullLightProjectedRankSource hν hr j a₀ b₀ c₀ L₀ u (cirInteriorTestOnGraph ν rate μ[false] v) :=
  cirLightToHeavyPhysicalRankSource_dividedTest hν hr j a₁ b₁ c₁ L₁ a₀ b₀ c₀ L₀ ha hb hc hL (C u) v

end DufetelleMath.MathematicalFinance
