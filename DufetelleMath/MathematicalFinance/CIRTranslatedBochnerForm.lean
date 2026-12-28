/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBoundedFields
import DufetelleMath.MathematicalFinance.CIRBochnerSpatialFormClass
import DufetelleMath.MathematicalFinance.CIRPriceShiftSpatialForm
import DufetelleMath.MathematicalFinance.CIRShiftedFormDerivative

/-! Physical translated CIR forms in the bounded time space. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTranslatedTimeFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTranslatedTimeFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S" => (Lp (V →L[ℝ] V →L[ℝ] ℝ) ⊤ τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d

/-- The normalized horizontal current map with the rank-one term included
when the complete linearization is used. -/
noncomputable def cirSelectedHorizontalFluxCoefficientMap (complete : Bool) :
    (B × B × B) →L[ℝ] V →L[ℝ] Lp ℝ 2 μe :=
  if complete then cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy
  else cirLocalHorizontalFluxCoefficientMap hν hr j heavy

/-- The physical translated spatial form, represented by bounded Bochner
coefficient fields. -/
noncomputable def cirBochnerTranslatedSpatialForm (complete : Bool) (a D c L σ q : W) (d : ℝ) : S :=
  cirBochnerSpatialFormClass hν hr ξ j heavy (cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete)
    (bochnerPair (P d a) (bochnerPair (P d D) (P d c)))
    (cirBochnerTranslatedScore hν hr j heavy d false L)
    (cirBochnerTranslatedScore hν hr j heavy d true σ) (P d q)

/-- Bounded-time smoothness of the six raw translation paths suffices for
the translated physical form. The correction of the horizontal test score
has the same regularity at every finite order. -/
theorem contDiff_cirBochnerTranslatedSpatialForm (complete : Bool) (a D c L σ q : W) (n : ℕ)
    (h : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b)) :
    ContDiff ℝ n (cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete a D c L σ q) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have ha := (h a (by simp)).contDiffAt (x := x)
  have hD := (h D (by simp)).contDiffAt (x := x)
  have hc := (h c (by simp)).contDiffAt (x := x)
  have hL := (contDiff_cirBochnerTranslatedScore hν hr j heavy n false L (h L (by simp))).contDiffAt (x := x)
  have hσ := (contDiff_cirBochnerTranslatedScore hν hr j heavy n true σ (h σ (by simp))).contDiffAt (x := x)
  have hq := (h q (by simp)).contDiffAt (x := x)
  exact contDiffAt_cirBochnerSpatialFormClass hν hr ξ j heavy
    (cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete)
    (contDiffAt_bochnerPair ha (contDiffAt_bochnerPair hD hc)) hL hσ hq

/-- The class of translated forms agrees with the pointwise translated
physical form at almost every time. -/
theorem cirBochnerTranslatedSpatialForm_ae (complete : Bool) (a D c L σ q : W) (d : ℝ) :
    cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete a D c L σ q d =ᵐ[τ] fun t =>
      let shift := cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j d heavy
      let a' := shift (a t)
      let D' := shift (D t)
      let c' := shift (c t)
      let L' := cirPriceShiftTestScore hν hr j d heavy false (L t)
      let σ' := cirPriceShiftTestScore hν hr j d heavy true (σ t)
      let q' := shift (q t)
      if complete then cirLinearizedSpatialForm hν hr ξ j heavy a' D' c' L' σ' q'
      else cirLocalSpatialForm hν hr ξ j heavy a' D' c' L' σ' q' := by
  let b := bochnerPair (P d a) (bochnerPair (P d D) (P d c))
  let U := cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete
  let L' := cirBochnerTranslatedScore hν hr j heavy d false L
  let σ' := cirBochnerTranslatedScore hν hr j heavy d true σ
  have he := cirBochnerSpatialFormClass_ae hν hr ξ j heavy U b L' σ' (P d q)
  refine he.trans ?_
  filter_upwards [bochnerPair_ae (P d a) (bochnerPair (P d D) (P d c)),bochnerPair_ae (P d D) (P d c),
    cirBochnerPriceShiftCoefficient_ae hν hr j heavy d a,cirBochnerPriceShiftCoefficient_ae hν hr j heavy d D,
    cirBochnerPriceShiftCoefficient_ae hν hr j heavy d c,cirBochnerPriceShiftCoefficient_ae hν hr j heavy d q,
    cirBochnerTranslatedScore_ae hν hr j heavy d false L,cirBochnerTranslatedScore_ae hν hr j heavy d true σ]
    with t hb hb' ha hD hc hq hL hσ
  change b t = _ at hb
  change L' t = _ at hL
  change σ' t = _ at hσ
  simp only [hb,hb',ha,hD,hc,hq,hL,hσ]
  cases complete <;> rfl

/-- The translated bounded form class intertwines the physical state and dual
translations, for either normalized horizontal current. -/
theorem cirBochnerTranslatedSpatialForm_intertwines (complete : Bool) (a D c L σ q : W) (d : ℝ) :
    ∀ᵐ t ∂τ, (cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete a D c L σ q d t).comp
      (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy) =
      (cirClosedEnergyGraph_priceShiftDual hν hr j d heavy).comp
        (cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete a D c L σ q 0 t) := by
  filter_upwards [cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy complete a D c L σ q d,
    cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy complete a D c L σ q 0] with t hd h₀
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete a D c L σ q
  change A d t = _ at hd
  change A 0 t = _ at h₀
  change (A d t).comp (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy) =
    (cirClosedEnergyGraph_priceShiftDual hν hr j d heavy).comp (A 0 t)
  rw [hd,h₀]
  simp only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  cases complete
  · exact cirLocalSpatialForm_priceShift hν hr j d heavy ξ (a t) (D t) (c t) (L t) (σ t) (q t) u v
  · exact cirLinearizedSpatialForm_priceShift hν hr j d heavy ξ (a t) (D t) (c t) (L t) (σ t) (q t) u v

end

end DufetelleMath.MathematicalFinance
