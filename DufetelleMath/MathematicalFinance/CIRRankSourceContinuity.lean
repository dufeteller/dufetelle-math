/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankSourcePairing
import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity

/-! Operator-norm continuity of the physical CIR rank-one sources. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirRankContinuousGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRankContinuousGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirRankContinuousSourceGroup (ν rate : ℝ) (μ μ' : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure μ'] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ' →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {Z : Type*} [TopologicalSpace Z] {ν rate : ℝ}
  (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "B" => (Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy) : Type)

/-- The physical rank-one dual source at either energy weight is continuous
in the essential supremum norms of the coefficient fields. -/
theorem continuous_cirPhysicalRankOneSource (a D c L : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c) (hL : Continuous L) :
    Continuous (fun t => cirPhysicalRankOneSource hν hr j heavy (a t) (D t) (c t) (L t)) := by
  let A (t : Z) := cirLocalSpatialForm hν hr 0 j heavy (a t) (D t) (c t) (L t) 0 0
  let P (t : Z) := cirLinearizedSpatialForm hν hr 0 j heavy (a t) (D t) (c t) (L t) 0 0
  have hA : Continuous A := continuous_cirLocalSpatialForm hν hr j heavy 0 a D c L (fun _ => 0) (fun _ => 0)
    ha hD hc hL continuous_const continuous_const
  have hP : Continuous P := continuous_cirLinearizedSpatialForm hν hr j heavy 0 a D c L (fun _ => 0) (fun _ => 0)
    ha hD hc hL continuous_const continuous_const
  have h (t : Z) : A t-P t = cirPhysicalRankOneSource hν hr j heavy (a t) (D t) (c t) (L t) := by
    have e : A t = P t+cirPhysicalRankOneSource hν hr j heavy (a t) (D t) (c t) (L t) :=
      cirLocalSpatialForm_eq_linearized_add_rankOne hν hr 0 j heavy (a t) (D t) (c t) (L t) 0 0
    rw [e,add_sub_cancel_left]
  have he : (fun t => cirPhysicalRankOneSource hν hr j heavy (a t) (D t) (c t) (L t)) = A-P :=
    funext fun t => (h t).symm
  rw [he]
  exact hA.sub hP

end

section

variable {Z : Type*} [TopologicalSpace Z] {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ₁ : Type)

omit [IsLocallyFiniteMeasure μ₁] in
/-- The physical lift of the light rank-one flux to the heavy pivot is
operator-norm continuous in the three heavy coefficients. -/
theorem continuous_cirLightToHeavyPhysicalRankFlux (a D c : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c) :
    Continuous (fun t => cirLightToHeavyPhysicalRankFlux hν hr j (a t) (D t) (c t)) := by
  let M := lpTopMultiplier μ₁ 2
  let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
  let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1
  let W := cirRankOneFactorLift hν hr j true false
  let R := cirRankOneFactorLift hν hr j true true
  have haM := M.continuous.comp (ha.const_smul (1/2 : ℝ) : Continuous (fun t => (1/2 : ℝ) • a t))
  have hcM := M.continuous.comp (hc.const_smul (ν/2) : Continuous (fun t => (ν/2) • c t))
  have hDM := M.continuous.comp (hD.sub (hc.const_smul (ν/2)) : Continuous (fun t => D t-(ν/2) • c t))
  change Continuous (fun t => (M ((1/2 : ℝ) • a t)).comp (W.comp kx) +
    (M ((ν/2) • c t)).comp (R.comp k)+(M (D t-(ν/2) • c t)).comp (W.comp k))
  exact ((haM.clm_comp continuous_const).add (hcM.clm_comp continuous_const)).add
    (hDM.clm_comp continuous_const)

/-- The heavy dual source supplied by a light state is continuous in the
heavy coefficients, including the logarithmic price score. -/
theorem continuous_cirLightToHeavyPhysicalRankSource (a D c L : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c) (hL : Continuous L) :
    Continuous (fun t => cirLightToHeavyPhysicalRankSource hν hr j (a t) (D t) (c t) (L t)) := by
  let M := lpTopMultiplier μ₁ 2
  let S := cirClosedEnergyGraph_hardyMul hν hr j true false
  let X := cirClosedEnergyGraph_component ν rate μ₁ 1
  let d := Real.sqrt (rate/ν)
  let P := (ContinuousLinearMap.compL ℝ V H ℝ).flip
  let F (t : Z) := cirLightToHeavyPhysicalRankFlux hν hr j (a t) (D t) (c t)
  let Y (t : Z) := X+d • (M (L t)).comp S
  have hF : Continuous F := continuous_cirLightToHeavyPhysicalRankFlux hν hr j a D c ha hD hc
  have hY : Continuous Y :=
    (continuous_const (y := X)).add (((M.continuous.comp hL).clm_comp (continuous_const (y := S))).const_smul d)
  change Continuous (fun t => ((P (Y t)).comp (innerSL ℝ)).comp (F t))
  exact ((P.continuous.comp hY).clm_comp continuous_const).clm_comp hF

end

end DufetelleMath.MathematicalFinance
