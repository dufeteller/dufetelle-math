/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankTransfer

/-! The known light moments provide a bounded load for the local
equation on the second weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

private noncomputable def testPair {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (Z : V →L[ℝ] H) : H →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip Z).comp (innerSL ℝ)

private theorem testPair_bound {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : V →L[ℝ] H} {C : ℝ} (hz : ‖Z‖ ≤ C) :
    ‖testPair Z‖ ≤ C := by
  have hc := (norm_nonneg Z).trans hz
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖inner ℝ f (Z v)‖ ≤ _
  exact (norm_inner_le_norm f (Z v)).trans
    ((mul_le_mul_of_nonneg_left (Z.le_of_opNorm_le hz v) (norm_nonneg f)).trans_eq (by ring))

private theorem continuous_testPair {ι H V : Type*} [TopologicalSpace ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z : ι → V →L[ℝ] H} {f : ι → H} (hz : Continuous Z) (hf : Continuous f) :
    Continuous (fun t => testPair (Z t) (f t)) :=
  ((innerSL ℝ).continuous.comp hf).clm_comp hz

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "U" => cirMovingPriceCorrection hν hr j heavy d
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "C" => cirHardyMultiplierBudget ν rate false

theorem norm_cirMovingHorizontalTest_le :
    ‖X+U‖ ≤ 1 + Real.sqrt (rate/ν)*B*C := by
  have hm : ‖M‖ ≤ C := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false
  have hp := d.nonneg
  have hc := (norm_nonneg M).trans hm
  have hu : ‖U‖ ≤ Real.sqrt (rate/ν)*B*C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [mul_assoc (Real.sqrt (rate/ν)*B)]
    exact (norm_cirMovingPriceCorrection_le hν hr j heavy d v).trans
      (mul_le_mul_of_nonneg_left ((M).le_of_opNorm_le hm v) (by positivity))
  exact (norm_add_le X U).trans (add_le_add (norm_cirClosedEnergyGraph_component_op_le 1) hu)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "F" => cirMovingRankTransfer hν hr j heavy s d α ha hb

noncomputable def cirMovingRankLoad : V₀ →L[ℝ] V →L[ℝ] ℝ := (testPair (X+U)).comp F

noncomputable def cirMovingRankLoadBudget (a₁ B : ℝ) :=
  (1 + Real.sqrt (rate/ν)*B*C)*cirMovingRankTransferBudget hν hr heavy a₁ B

theorem cirMovingRankLoad_apply (u : V₀) (v : V) :
    cirMovingRankLoad hν hr j heavy s d α ha hb u v = inner ℝ (F u) (X v + U v) := rfl

theorem norm_cirMovingRankLoad_le :
    ‖cirMovingRankLoad hν hr j heavy s d α ha hb‖ ≤
      cirMovingRankLoadBudget hν hr heavy a₁ B :=
  cirMovingComp_norm_le (testPair_bound (norm_cirMovingHorizontalTest_le hν hr j heavy d))
    (norm_cirMovingRankTransfer_le hν hr j heavy s d α ha hb)

section Time
variable {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
  {surface : ι → CIRMovingSurfaceAt a₀ a₁ r} {drift : ι → CIRMovingDriftAt B}
  {tilt : ι → ℝ} (hn : ∀ t, 0 ≤ tilt t) (hm : ∀ t, tilt t ≤ rate/4)

theorem continuous_cirMovingRankLoad_apply (h : HasCIRMovingPricePath surface drift)
    (t₀ : ι) (ht : Continuous tilt) (u : V₀) :
    Continuous (fun t => cirMovingRankLoad hν hr j heavy (surface t) (drift t)
      (tilt t) (hn t) (hm t) u) :=
  continuous_testPair ((continuous_const (y := X)).add
    (continuous_cirMovingPriceCorrection hν hr j heavy h t₀))
    (continuous_cirMovingRankTransfer_apply hν hr j heavy hn hm h ht u)
end Time

end DufetelleMath.MathematicalFinance
