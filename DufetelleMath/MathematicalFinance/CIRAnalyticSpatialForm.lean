/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerSpatialFormClass
import Foundations.Analysis.AnalyticBochnerEnergyForm

/-! Polynomial dependence of the spatial CIR form in bounded time norm. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirAnalyticFormClassGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAnalyticFormClassGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirAnalyticFormClassCoordinateGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

noncomputable local instance cirAnalyticFormClassFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "K" => (V →L[ℝ] H)
local notation "J" => (V →L[ℝ] V →L[ℝ] ℝ)

private noncomputable def cirAnalyticFormScoreX : B →L[ℝ] K := cirFluxTestScoreCoefficientMap hν hr j heavy false
private noncomputable def cirAnalyticFormScoreY : B →L[ℝ] K := cirFluxTestScoreCoefficientMap hν hr j heavy true
private noncomputable def cirAnalyticFormReaction : B →L[ℝ] K :=
  ((ContinuousLinearMap.compL ℝ V H H).flip (cirClosedEnergyGraph_component ν rate μe 0)).comp
    (lpTopMultiplier μe 2)

/-- The spatial CIR class is analytic in bounded parameter-dependent
currents, horizontal and vertical scores, and the reaction field. -/
theorem analyticAt_cirBochnerSpatialFormClass {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : (B × B × B) →L[ℝ] K) {b : D → Lp (B × B × B) ⊤ τ} {L σ q : D → Lp B ⊤ τ}
    {d : D} (hb : AnalyticAt ℝ b d) (hL : AnalyticAt ℝ L d) (hσ : AnalyticAt ℝ σ d)
    (hq : AnalyticAt ℝ q d) :
    AnalyticAt ℝ (fun t => cirBochnerSpatialFormClass hν hr ξ j heavy P (b t) (L t) (σ t) (q t)) d := by
  let E : K →L[ℝ] K →L[ℝ] J := energyFluxPairCLM (U := V) («H» := H)
  let C₀ := cirAnalyticFormScoreX hν hr j heavy
  let C₁ := cirAnalyticFormScoreY hν hr j heavy
  let C₂ : B →L[ℝ] K := cirAnalyticFormReaction (ν := ν) (rate := rate) j heavy
  let x := cirClosedEnergyGraph_component ν rate μe 1
  let y := cirClosedEnergyGraph_component ν rate μe 2
  let g := (ξ^2/2) • y
  let s := cirClosedEnergyGraph_component ν rate μe 0
  have hF :=
    @analyticAt_bochnerEnergyFormClass ℝ (B × B × B) B K J D _ τ _ _ _ _ _ _ _ _ _ _
      E P C₀ C₁ C₂ x y g s b L σ q d hb hL hσ hq
  apply hF.congr
  refine Eventually.of_forall fun t => ?_
  have h₀ := @bochnerEnergyFormClass_ae ℝ (B × B × B) B K J _ τ _ _ _ _ _ _ _ _
    E P C₀ C₁ C₂ x y g s (b t) (L t) (σ t) (q t)
  have h₁ := cirBochnerSpatialFormClass_ae hν hr ξ j heavy P (b t) (L t) (σ t) (q t)
  apply Lp.ext
  refine h₀.trans ?_
  refine EventuallyEq.trans (ae_of_all _ fun r => ?_) h₁.symm
  ext u v : 2
  simp only [add_apply]
  change (⟪P (b t r) u,(x+C₀ (L t r)) v⟫_ℝ+⟪g u,(y+C₁ (σ t r)) v⟫_ℝ)+⟪C₂ (q t r) u,s v⟫_ℝ =
    (⟪P (b t r) u,(x+C₀ (L t r)) v⟫_ℝ+⟪g u,(y+C₁ (σ t r)) v⟫_ℝ)+(⟪C₂ (q t r) u,s v⟫_ℝ+⟪(0 : H),0⟫_ℝ)
  rw [inner_zero_left,add_zero]

end

end DufetelleMath.MathematicalFinance
