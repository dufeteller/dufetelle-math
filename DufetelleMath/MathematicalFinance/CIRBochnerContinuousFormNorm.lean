/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRUniformContinuousFormNorm
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Uniform norm transfer from compact coefficient paths to physical Bochner forms. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirBochnerContinuousFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerContinuousFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "C" => cirHardyMultiplierBudget ν rate false

noncomputable local instance cirBochnerContinuousFormGroup : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- At zero price shift, passing to bounded Bochner classes commutes
with forming the physical local or linearized spatial form. -/
theorem cirBochnerTranslatedSpatialForm_zero_boundedPaths (hT : 0 ≤ T) (complete : Bool)
    (a D c L σ q : C(Θ,B)) :
    let b := boundedBochnerTimePath hT
    cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete (b a) (b D) (b c) (b L) (b σ) (b q) 0 =
      boundedBochnerTimePath hT (cirContinuousSelectedSpatialForm hν hr ξ j heavy complete a D c L σ q) := by
  intro b
  let P := cirContinuousSelectedSpatialForm hν hr ξ j heavy complete a D c L σ q
  apply Lp.ext
  filter_upwards [cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy complete (b a) (b D) (b c) (b L) (b σ) (b q) 0,
    boundedBochnerTimePath_ae hT a,boundedBochnerTimePath_ae hT D,boundedBochnerTimePath_ae hT c,
    boundedBochnerTimePath_ae hT L,boundedBochnerTimePath_ae hT σ,boundedBochnerTimePath_ae hT q,
    boundedBochnerTimePath_ae hT P] with t ht ha hb hc hL hσ hq hp
  let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete (b a) (b D) (b c) (b L) (b σ) (b q) 0
  let p := projIcc 0 T hT t
  have ht' : B₀ t = (if complete then
      cirLinearizedSpatialForm hν hr ξ j heavy (b a t) (b D t) (b c t) (b L t) (b σ t) (b q t)
    else cirLocalSpatialForm hν hr ξ j heavy (b a t) (b D t) (b c t) (b L t) (b σ t) (b q t)) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero] using ht
  change b a t = a p at ha
  change b D t = D p at hb
  change b c t = c p at hc
  change b L t = L p at hL
  change b σ t = σ p at hσ
  change b q t = q p at hq
  change B₀ t = (boundedBochnerTimePath hT P) t
  rw [hp,ht',ha,hb,hc,hL,hσ,hq]
  cases complete <;> rfl

/-- The compact-path budget also bounds the physical Bochner space form.
The constant depends only on the common physical coefficient envelope. -/
theorem norm_cirBochnerTranslatedSpatialForm_zero_boundedPaths_le (hT : 0 ≤ T) (complete : Bool)
    (a D c L σ q : C(Θ,B)) {M K : ℝ} (hM : 0 ≤ M)
    (hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete‖ ≤ K)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M)
    (hσ : ∀ t, ‖σ t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M) :
    let b := boundedBochnerTimePath hT
    ‖cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete (b a) (b D) (b c) (b L) (b σ) (b q) 0‖ ≤
      K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M := by
  intro b
  let P := cirContinuousSelectedSpatialForm hν hr ξ j heavy complete a D c L σ q
  have hP : ‖P‖ ≤ K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M :=
    norm_cirContinuousSelectedSpatialForm_uniform_le hν hr ξ j heavy complete a D c L σ q hM hK hb hL hσ hq
  have he := cirBochnerTranslatedSpatialForm_zero_boundedPaths hν hr ξ j heavy hT complete a D c L σ q
  exact (congrArg norm he).le.trans ((norm_boundedBochnerTimePath_le hT P).trans hP)

end DufetelleMath.MathematicalFinance
