/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.LpTopMultiplierContinuity
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Operator-norm continuous CIR form families from continuous bounded coefficients. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirContinuousFormNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirContinuousFormNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section Coefficients

variable {Z : Type*} [TopologicalSpace Z] {ν rate : ℝ}
  (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)

/-- The local normalized horizontal flux varies continuously in the
operator norm when all three coefficient fields do. -/
theorem continuous_cirLocalHorizontalFlux (a D c : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c) :
    Continuous (fun t => cirLocalHorizontalFlux hν hr j heavy (a t) (D t) (c t)) := by
  let M := lpTopMultiplier μe 2
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  let I := cirClosedEnergyGraph_hardyMul hν hr j heavy true
  let S := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let d := (Real.sqrt (rate/ν))⁻¹
  have haM := M.continuous.comp (ha.const_smul (1/2 : ℝ) : Continuous (fun t => (1/2 : ℝ) • a t))
  have hcM := M.continuous.comp hc
  have hbM := M.continuous.comp (hc.const_smul ν : Continuous (fun t => ν • c t))
  have heM := M.continuous.comp ((hD.const_smul (rate/ν)).sub (hc.const_smul rate) :
    Continuous (fun t => (rate/ν) • D t-rate • c t))
  change Continuous (fun t => (M ((1/2 : ℝ) • a t)).comp X + d • (M (c t)).comp Y +
    d • ((M (ν • c t)).comp I+(M ((rate/ν) • D t-rate • c t)).comp S))
  exact ((haM.clm_comp continuous_const).add ((hcM.clm_comp (continuous_const (y := Y))).const_smul d)).add
    (((hbM.clm_comp (continuous_const (y := I))).add (heM.clm_comp (continuous_const (y := S)))).const_smul d)

/-- The rank-one current depends continuously on its bounded coefficient
fields in operator norm. -/
theorem continuous_cirLinearizedRankOneFlux (a D c : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c) :
    Continuous (fun t => cirLinearizedRankOneFlux hν hr j heavy (a t) (D t) (c t)) := by
  let M := lpTopMultiplier μe 2
  let k := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
  let kx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
  let W := cirRankOneFactorLift hν hr j heavy false
  let R := cirRankOneFactorLift hν hr j heavy true
  have haM := M.continuous.comp (ha.const_smul (1/2 : ℝ) : Continuous (fun t => (1/2 : ℝ) • a t))
  have hcM := M.continuous.comp (hc.const_smul (ν/2) : Continuous (fun t => (ν/2) • c t))
  have hDM := M.continuous.comp (hD.sub (hc.const_smul (ν/2)) : Continuous (fun t => D t-(ν/2) • c t))
  change Continuous (fun t => (M ((1/2 : ℝ) • a t)).comp (W.comp kx) +
    (M ((ν/2) • c t)).comp (R.comp k)+(M (D t-(ν/2) • c t)).comp (W.comp k))
  exact ((haM.clm_comp continuous_const).add (hcM.clm_comp continuous_const)).add
    (hDM.clm_comp continuous_const)

private theorem continuous_cirFluxTestCoordinate (vertical : Bool) (b : Z → B) (hb : Continuous b) :
    Continuous (fun t => cirEnergyFluxTestCoordinate hν hr j heavy vertical
      (Lp.aestronglyMeasurable (b t)) (ae_norm_le_Lp_top (b t))) := by
  let M := lpTopMultiplier μe 2
  let S := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let X := cirClosedEnergyGraph_component ν rate μe (if vertical then 2 else 1)
  let d := if vertical then 1 else Real.sqrt (rate/ν)
  change Continuous (fun t => X + d • (M (b t)).comp S)
  exact (continuous_const (y := X)).add (((M.continuous.comp hb).clm_comp (continuous_const (y := S))).const_smul d)

private theorem continuous_cirEnergyFluxForm_of_fields
    (F G X Y : Z → V →L[ℝ] H) (hF : Continuous F) (hG : Continuous G)
    (hX : Continuous X) (hY : Continuous Y) :
    Continuous (fun t => cirEnergyFluxForm (F t) (G t) (X t) (Y t)) := by
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let P := (ContinuousLinearMap.compL ℝ V H ℝ).flip
  change Continuous (fun t => ((P (X t)).comp I).comp (F t)+((P (Y t)).comp I).comp (G t))
  exact (((P.continuous.comp hX).clm_comp continuous_const).clm_comp hF).add
    (((P.continuous.comp hY).clm_comp continuous_const).clm_comp hG)

private theorem continuous_cirSpatialForm_of_fields (ξ : ℝ) (F : Z → V →L[ℝ] H)
    (L σ q : Z → B) (hF : Continuous F) (hL : Continuous L) (hσ : Continuous σ) (hq : Continuous q) :
    let S := cirClosedEnergyGraph_component ν rate μe 0
    let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2
    let X (t : Z) := cirEnergyFluxTestCoordinate hν hr j heavy false
      (Lp.aestronglyMeasurable (L t)) (ae_norm_le_Lp_top (L t))
    let Y (t : Z) := cirEnergyFluxTestCoordinate hν hr j heavy true
      (Lp.aestronglyMeasurable (σ t)) (ae_norm_le_Lp_top (σ t))
    let Q (t : Z) := (lpTopMultiplier μe 2 (q t)).comp S
    Continuous (fun t => cirEnergyFluxForm (F t) G (X t) (Y t)+cirEnergyFluxForm (Q t) 0 S 0) := by
  intro S G X Y Q
  have hX : Continuous X := continuous_cirFluxTestCoordinate hν hr j heavy false L hL
  have hY : Continuous Y := continuous_cirFluxTestCoordinate hν hr j heavy true σ hσ
  have hQ : Continuous Q := ((lpTopMultiplier μe 2).continuous.comp hq).clm_comp continuous_const
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ V (V →L[ℝ] ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  exact (continuous_cirEnergyFluxForm_of_fields j heavy F (fun _ => G) X Y hF continuous_const hX hY).add
    (continuous_cirEnergyFluxForm_of_fields j heavy Q (fun _ => 0) (fun _ => S) (fun _ => 0)
      hQ continuous_const continuous_const continuous_const)

/-- The actual local CIR variational form is continuous for coefficients
continuous in the essential supremum norm. -/
theorem continuous_cirLocalSpatialForm (ξ : ℝ) (a D c L σ q : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c)
    (hL : Continuous L) (hσ : Continuous σ) (hq : Continuous q) :
    Continuous (fun t => cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t)) := by
  let F (t : Z) := cirLocalHorizontalFlux hν hr j heavy (a t) (D t) (c t)
  have hF : Continuous F := continuous_cirLocalHorizontalFlux hν hr j heavy a D c ha hD hc
  exact continuous_cirSpatialForm_of_fields hν hr j heavy ξ F L σ q hF hL hσ hq

/-- The actual CIR variational form including rank one is continuous for
coefficients continuous in the essential supremum norm. -/
theorem continuous_cirLinearizedSpatialForm (ξ : ℝ) (a D c L σ q : Z → B)
    (ha : Continuous a) (hD : Continuous D) (hc : Continuous c)
    (hL : Continuous L) (hσ : Continuous σ) (hq : Continuous q) :
    Continuous (fun t => cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t)) := by
  let F (t : Z) := cirLinearizedHorizontalFlux hν hr j heavy (a t) (D t) (c t)
  have hF : Continuous F := (continuous_cirLocalHorizontalFlux hν hr j heavy a D c ha hD hc).sub
    (continuous_cirLinearizedRankOneFlux hν hr j heavy a D c ha hD hc)
  exact continuous_cirSpatialForm_of_fields hν hr j heavy ξ F L σ q hF hL hσ hq

end Coefficients

end DufetelleMath.MathematicalFinance
