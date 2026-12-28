/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredPriceAdjoint

/-! Restrict the physical price translation of a dual source to the centered graph. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirCenteredRestrictionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredRestrictionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

private theorem compLpL_comp_apply {α X Y Z : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : X →L[ℝ] Y) (B : Y →L[ℝ] Z) (x : Lp X 2 μ) :
    (B.comp A).compLpL 2 μ x = B.compLpL 2 μ (A.compLpL 2 μ x) := by
  apply Lp.ext
  filter_upwards [(B.comp A).coeFn_compLpL x,B.coeFn_compLpL (A.compLpL 2 μ x),A.coeFn_compLpL x]
    with t ht₀ ht₁ ht₂
  rw [ht₀,ht₁,ht₂]
  rfl

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)

/-- A physical source restricted to the zero-marginal test graph. -/
noncomputable def cirCenteredFluxSourceRestriction : (V →L[ℝ] ℝ) →L[ℝ] (Vc →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Vc V ℝ).flip (cirCenteredGraphSubmodule hν hr j heavy).subtypeL

/-- Restriction to the centered graph cannot increase the dual norm. -/
theorem norm_cirCenteredFluxSourceRestriction_le :
    ‖cirCenteredFluxSourceRestriction hν hr j heavy‖ ≤ 1 := by
  let I := (cirCenteredGraphSubmodule hν hr j heavy).subtypeL
  have hi : ‖I‖ ≤ 1 := Submodule.norm_subtypeL_le _
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖f.comp I‖ ≤ 1*‖f‖
  exact (f.opNorm_comp_le I).trans (by
    simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_left hi (norm_nonneg f))

/-- Restriction commutes with the dual price translation. -/
theorem cirCenteredFluxSourceRestriction_comp_priceShift (h : ℝ) :
    let I := cirCenteredFluxSourceRestriction hν hr j heavy
    let P := cirClosedEnergyGraph_priceShiftDual hν hr j h heavy
    let Q := cirCenteredGraph_priceShiftDual hν hr j heavy h
    I.comp P = Q.comp I := by
  intro I P Q
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The translated source difference in the centered Bochner dual is at
most the corresponding difference before restriction. -/
theorem norm_cirCenteredFluxSourceRestriction_priceShift_sub_le
    (h : ℝ) (F : Lp (V →L[ℝ] ℝ) 2 τ) :
    let I := (cirCenteredFluxSourceRestriction hν hr j heavy).compLpL 2 τ
    let P := (cirClosedEnergyGraph_priceShiftDual hν hr j h heavy).compLpL 2 τ
    let Q := (cirCenteredGraph_priceShiftDual hν hr j heavy h).compLpL 2 τ
    ‖Q (I F)-I F‖ ≤ ‖P F-F‖ := by
  intro I P Q
  let A := cirCenteredFluxSourceRestriction hν hr j heavy
  let B := cirClosedEnergyGraph_priceShiftDual hν hr j h heavy
  let C := cirCenteredGraph_priceShiftDual hν hr j heavy h
  have hAC : A.comp B = C.comp A := cirCenteredFluxSourceRestriction_comp_priceShift hν hr j heavy h
  have he : Q (I F) = I (P F) := (compLpL_comp_apply A C F).symm.trans
    ((congrArg (fun L => L.compLpL 2 τ F) hAC.symm).trans (compLpL_comp_apply B A F))
  have hI : ‖I‖ ≤ 1 := (A.norm_compLpL_le (p := 2) (μ := τ)).trans
    (norm_cirCenteredFluxSourceRestriction_le hν hr j heavy)
  have hNorm : ‖I (P F-F)‖ ≤ ‖P F-F‖ := (I.le_opNorm _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hI (norm_nonneg (P F-F)))
  have e : Q (I F)-I F = I (P F-F) := (congrArg (fun f => f-I F) he).trans (I.map_sub _ _).symm
  exact (congrArg norm e).trans_le hNorm

end

end DufetelleMath.MathematicalFinance
