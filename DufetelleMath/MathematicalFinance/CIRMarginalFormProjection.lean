/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCollectedMarginalForm

/-! The collected scalar price coefficients of the full CIR linearization. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMarginalFormProjectionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMarginalFormProjectionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "B₂" => (Lp ℝ ⊤ μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "S" => (cirClosedEnergyMarginal hν hr j false).comp (K).subtypeL
local notation "D" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K).subtypeL
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "M" => cirClosedEnergyMarginal hν hr j false
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "p" => cirConstantMarginalProjection hν hr j false

/-- Testing the full form by a factor-constant function depends only on
the scalar marginal of the trial state. -/
theorem cirFullLinearizedSpatialForm_project_marginal (ξ : ℝ) (a b c L q : B₂)
    (a₀ b₀ c₀ L₀ q₀ : B) (ha : a =ᵐ[μe] fun z => a₀ z.1) (hb : b =ᵐ[μe] fun z => b₀ z.1)
    (hc : c =ᵐ[μe] fun z => c₀ z.1) (hL : L =ᵐ[μe] fun z => L₀ z.1)
    (hq : q =ᵐ[μe] fun z => q₀ z.1) (u : V) (v : K) :
    cirFullLinearizedSpatialForm hν hr j ξ a b c L q u v.val =
      weightedScalarPriceForm S D ((1/2 : ℝ) • a₀) b₀
        (bochnerScalarMul L₀ ((1/2 : ℝ) • a₀)) (bochnerScalarMul L₀ b₀+q₀) (p u) v := by
  let A := cirFullLinearizedSpatialForm hν hr j ξ a b c L q
  have hu : M (u-P u) = 0 := by rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]
  have hv : P v.val = v.val := (mem_cirConstantMarginalGraph_iff hν hr j false _).mp v.property
  have hz : A (u-P u) v.val = 0 := by
    change cirFullLinearizedSpatialForm hν hr j ξ a b c L q (u-P u) v.val = _
    rw [cirFullLinearizedSpatialForm_on_centered hν hr j ξ a b c L q (u-P u) hu,← hv]
    exact cirLinearizedSpatialForm_light_constantTest_zero hν hr ξ j a b c L q
      a₀ b₀ c₀ L₀ q₀ ha hb hc hL hq (u-P u) v.val hu
  have hP : (p u).val = P u := rfl
  change A u v.val = _
  have hAP : A u v.val = A (P u) v.val := by
    calc
      A u v.val = A (u-P u+P u) v.val := by rw [sub_add_cancel]
      _ = A (P u) v.val := by rw [map_add,add_apply,hz,zero_add]
  rw [hAP,← hP]
  exact cirFullLinearizedSpatialForm_on_constantMarginals hν hr j ξ a b c L q a₀ b₀ c₀ L₀ q₀ ha hb hc hL hq (p u) v

end DufetelleMath.MathematicalFinance
