/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyFormDerivative
import Foundations.Analysis.SmoothBochnerEnergyForm
import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps

/-! Polynomial dependence of the spatial CIR form in bounded time norm. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirFormClassGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFormClassGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirFormClassCoordinateGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

noncomputable local instance cirFormClassFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

private noncomputable def cirFormScoreX : B →L[ℝ] K := cirFluxTestScoreCoefficientMap hν hr j heavy false
private noncomputable def cirFormScoreY : B →L[ℝ] K := cirFluxTestScoreCoefficientMap hν hr j heavy true
private noncomputable def cirFormReaction : B →L[ℝ] K :=
  ((ContinuousLinearMap.compL ℝ V H H).flip (cirClosedEnergyGraph_component ν rate μe 0)).comp
    (lpTopMultiplier μe 2)

private noncomputable def cirSpatialFormClassMap (P : (B × B × B) →L[ℝ] K) :
    {f : (Lp (B × B × B) ⊤ τ × Lp B ⊤ τ × Lp B ⊤ τ × Lp B ⊤ τ) → Lp J ⊤ τ // ContDiff ℝ ⊤ f} :=
  @smoothBochnerEnergyForm ℝ (B × B × B) B K J _ τ _ _ _ _ _ _ _ _
    (energyFluxPairCLM (U := V) («H» := H)) P (cirFormScoreX hν hr j heavy) (cirFormScoreY hν hr j heavy)
    (cirFormReaction j heavy) (cirClosedEnergyGraph_component ν rate μe 1) (cirClosedEnergyGraph_component ν rate μe 2)
    ((ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2) (cirClosedEnergyGraph_component ν rate μe 0)

/-- The spatial CIR form as a bounded Bochner class, using either the
local or the original full normalized horizontal current map. -/
noncomputable def cirBochnerSpatialFormClass
    (P : (B × B × B) →L[ℝ] K) (b : Lp (B × B × B) ⊤ τ) (L σ q : Lp B ⊤ τ) : Lp J ⊤ τ :=
  (cirSpatialFormClassMap hν hr ξ j heavy P).val (b,L,σ,q)

/-- The physical forms inherit the parameter regularity of the bounded
coefficient and score paths. -/
theorem contDiffAt_cirBochnerSpatialFormClass {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : (B × B × B) →L[ℝ] K) {b : D → Lp (B × B × B) ⊤ τ} {L σ q : D → Lp B ⊤ τ}
    {d : D} {n : ℕ∞ω} (hb : ContDiffAt ℝ n b d) (hL : ContDiffAt ℝ n L d) (hσ : ContDiffAt ℝ n σ d)
    (hq : ContDiffAt ℝ n q d) :
    ContDiffAt ℝ n (fun t => cirBochnerSpatialFormClass hν hr ξ j heavy P (b t) (L t) (σ t) (q t)) d := by
  let M := cirSpatialFormClassMap (T := T) hν hr ξ j heavy P
  have hM : ContDiff ℝ n M.val := M.prop.of_le le_top
  have hData := hb.prodMk (hL.prodMk (hσ.prodMk hq))
  change ContDiffAt ℝ n (fun t => M.val (b t,L t,σ t,q t)) d
  exact hM.contDiffAt.comp d hData

/-- The bounded class evaluates almost everywhere to the physical form
with the corresponding pointwise normalized currents. -/
theorem cirBochnerSpatialFormClass_ae
    (P : (B × B × B) →L[ℝ] K) (b : Lp (B × B × B) ⊤ τ) (L σ q : Lp B ⊤ τ) :
    cirBochnerSpatialFormClass hν hr ξ j heavy P b L σ q =ᵐ[τ] fun t =>
      cirEnergyFluxForm (P (b t)) ((ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2)
        (cirClosedEnergyGraph_component ν rate μe 1+cirFormScoreX hν hr j heavy (L t))
        (cirClosedEnergyGraph_component ν rate μe 2+cirFormScoreY hν hr j heavy (σ t))+
      cirEnergyFluxForm (cirFormReaction j heavy (q t)) 0 (cirClosedEnergyGraph_component ν rate μe 0) 0 := by
  have he := @bochnerEnergyFormClass_ae ℝ (B × B × B) B K J _ τ _ _ _ _ _ _ _ _
    (energyFluxPairCLM (U := V) («H» := H)) P (cirFormScoreX hν hr j heavy) (cirFormScoreY hν hr j heavy)
    (cirFormReaction j heavy) (cirClosedEnergyGraph_component ν rate μe 1) (cirClosedEnergyGraph_component ν rate μe 2)
    ((ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2) (cirClosedEnergyGraph_component ν rate μe 0) b L σ q
  refine he.trans (ae_of_all _ fun t => ?_)
  ext u v : 2
  let x := cirClosedEnergyGraph_component ν rate μe 1+cirFormScoreX hν hr j heavy (L t)
  let y := cirClosedEnergyGraph_component ν rate μe 2+cirFormScoreY hν hr j heavy (σ t)
  let g := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2
  let f := P (b t)
  let r := cirFormReaction (ν := ν) (rate := rate) j heavy (q t)
  let s := cirClosedEnergyGraph_component ν rate μe 0
  simp only [add_apply,energyFluxPairCLM_apply]
  change (⟪f u,x v⟫_ℝ+⟪g u,y v⟫_ℝ)+⟪r u,s v⟫_ℝ =
    (⟪f u,x v⟫_ℝ+⟪g u,y v⟫_ℝ)+(⟪r u,s v⟫_ℝ+⟪(0 : H),0⟫_ℝ)
  rw [inner_zero_left,add_zero]

end

end DufetelleMath.MathematicalFinance
