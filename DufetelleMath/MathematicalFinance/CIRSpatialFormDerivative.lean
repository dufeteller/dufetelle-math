/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyFormDerivative
import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps

/-! Operator-norm derivatives of the local and linearized physical forms. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirFormDerivativeGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFormDerivativeGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirFormDerivativeFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)

private noncomputable def cirDerivativeCoordinate (vertical : Bool) (L : B) : V →L[ℝ] H :=
  cirEnergyFluxTestCoordinate hν hr j heavy vertical (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)

private noncomputable def cirDerivativeReaction (q : B) : V →L[ℝ] H :=
  (lpTopMultiplier μe 2 q).comp (cirClosedEnergyGraph_component ν rate μe 0)

/-- The differential of the physical spatial form in its bounded
coefficient fields uses the current and the two score derivatives. -/
noncomputable def cirSpatialFormCoefficientDerivative
    (P : (B × B × B) →L[ℝ] V →L[ℝ] H) (b b' : B × B × B) (L σ L' σ' q' : B) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2
  let S := cirClosedEnergyGraph_component ν rate μe 0
  cirEnergyFluxForm (P b') 0
      (cirDerivativeCoordinate hν hr j heavy false L) (cirDerivativeCoordinate hν hr j heavy true σ) +
    cirEnergyFluxForm (P b) G
      (cirFluxTestScoreCoefficientMap hν hr j heavy false L') (cirFluxTestScoreCoefficientMap hν hr j heavy true σ') +
    cirEnergyFluxForm (cirDerivativeReaction j heavy q') 0 S 0

private theorem hasDerivAt_cirSpatialFormCoefficientPaths
    (P : (B × B × B) →L[ℝ] V →L[ℝ] H)
    {b : ℝ → B × B × B} {L σ q : ℝ → B} {b' : B × B × B} {L' σ' q' : B} {h : ℝ}
    (hb : HasDerivAt b b' h) (hL : HasDerivAt L L' h) (hσ : HasDerivAt σ σ' h) (hq : HasDerivAt q q' h) :
    let S := cirClosedEnergyGraph_component ν rate μe 0
    let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μe 2
    HasDerivAt (fun d =>
      cirEnergyFluxForm (P (b d)) G (cirDerivativeCoordinate hν hr j heavy false (L d))
        (cirDerivativeCoordinate hν hr j heavy true (σ d))+
      cirEnergyFluxForm (cirDerivativeReaction j heavy (q d)) 0 S 0)
      (cirSpatialFormCoefficientDerivative hν hr ξ j heavy P (b h) b' (L h) (σ h) L' σ' q') h := by
  intro S G
  let X₀ := cirClosedEnergyGraph_component ν rate μe 1
  let Y₀ := cirClosedEnergyGraph_component ν rate μe 2
  let U := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let W := cirFluxTestScoreCoefficientMap hν hr j heavy true
  have hP : HasFDerivAt (fun x : B × B × B => P x) P (b h) := P.hasFDerivAt
  have hF : HasDerivAt (fun d => P (b d)) (P b') h := hP.comp_hasDerivAt h hb
  have hU : HasFDerivAt (fun x : B => U x) U (L h) := U.hasFDerivAt
  have hW : HasFDerivAt (fun x : B => W x) W (σ h) := W.hasFDerivAt
  have hU' : HasDerivAt (fun d => U (L d)) (U L') h := hU.comp_hasDerivAt h hL
  have hW' : HasDerivAt (fun d => W (σ d)) (W σ') h := hW.comp_hasDerivAt h hσ
  have hx : HasDerivAt (fun d => X₀+U (L d)) (U L') h := by
    have hX := @HasDerivAt.fun_add ℝ _ (V →L[ℝ] H) _ _ _ _ _ _ h (hasDerivAt_const h X₀) hU'
    rwa [zero_add] at hX
  have hy : HasDerivAt (fun d => Y₀+W (σ d)) (W σ') h := by
    have hY := @HasDerivAt.fun_add ℝ _ (V →L[ℝ] H) _ _ _ _ _ _ h (hasDerivAt_const h Y₀) hW'
    rwa [zero_add] at hY
  let R := ((ContinuousLinearMap.compL ℝ V H H).flip S).comp (lpTopMultiplier μe 2)
  have hr₀ : HasFDerivAt (fun x : B => R x) R (q h) := R.hasFDerivAt
  have hr₁ : HasDerivAt (fun d => R (q d)) (R q') h := hr₀.comp_hasDerivAt h hq
  have hA := hasDerivAt_cirEnergyFluxForm hF (hasDerivAt_const h G) hx hy
  have hQ := hasDerivAt_cirEnergyFluxForm hr₁ (hasDerivAt_const h (0 : V →L[ℝ] H))
    (hasDerivAt_const h S) (hasDerivAt_const h (0 : V →L[ℝ] H))
  have hSum := @HasDerivAt.fun_add ℝ _ (V →L[ℝ] V →L[ℝ] ℝ)
    (cirFormDerivativeFormGroup ν rate μe) _ _ _ _ _ h hA hQ
  have hz : cirEnergyFluxForm (R (q h)) 0 0 0 = 0 := by
    ext u v : 2
    change ⟪R (q h) u,(0 : H)⟫_ℝ+⟪(0 : H),0⟫_ℝ = 0
    simp
  rw [hz,add_zero] at hSum
  exact hSum

/-- The normalized local physical form is differentiable along
differentiable paths of the six bounded coefficients. -/
theorem hasDerivAt_cirLocalSpatialForm_coefficientPaths
    {b : ℝ → B × B × B} {L σ q : ℝ → B} {b' : B × B × B} {L' σ' q' : B} {h : ℝ}
    (hb : HasDerivAt b b' h) (hL : HasDerivAt L L' h) (hσ : HasDerivAt σ σ' h) (hq : HasDerivAt q q' h) :
    HasDerivAt (fun d => cirLocalSpatialForm hν hr ξ j heavy (b d).1 (b d).2.1 (b d).2.2 (L d) (σ d) (q d))
      (cirSpatialFormCoefficientDerivative hν hr ξ j heavy (cirLocalHorizontalFluxCoefficientMap hν hr j heavy)
        (b h) b' (L h) (σ h) L' σ' q') h :=
  hasDerivAt_cirSpatialFormCoefficientPaths hν hr ξ j heavy
    (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) hb hL hσ hq

/-- The physical form including the original gamma rank-one correction
has the same operator-norm derivative formula with its full current map. -/
theorem hasDerivAt_cirLinearizedSpatialForm_coefficientPaths
    {b : ℝ → B × B × B} {L σ q : ℝ → B} {b' : B × B × B} {L' σ' q' : B} {h : ℝ}
    (hb : HasDerivAt b b' h) (hL : HasDerivAt L L' h) (hσ : HasDerivAt σ σ' h) (hq : HasDerivAt q q' h) :
    HasDerivAt (fun d => cirLinearizedSpatialForm hν hr ξ j heavy (b d).1 (b d).2.1 (b d).2.2 (L d) (σ d) (q d))
      (cirSpatialFormCoefficientDerivative hν hr ξ j heavy (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy)
        (b h) b' (L h) (σ h) L' σ' q') h :=
  hasDerivAt_cirSpatialFormCoefficientPaths hν hr ξ j heavy
    (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy) hb hL hσ hq

end

end DufetelleMath.MathematicalFinance
