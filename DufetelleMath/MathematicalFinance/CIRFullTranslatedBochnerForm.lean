/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullLinearizedBochnerForm
import DufetelleMath.MathematicalFinance.CIRCenteredProjectionPriceShift
import Foundations.Analysis.BochnerProjectedSpatialForm

/-! Price translation of the full light CIR form, with both spatial blocks. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullTranslatedFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullTranslatedFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirFullTranslatedFormOperatorGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "R" => ContinuousLinearMap.id ℝ V-P

local notation "S" => (Lp (V →L[ℝ] Y) ⊤ τ : Type)
local notation "U" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d false
local notation "C" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j false τ d

/-- Translate the full light form, preserving its scalar and centered current terms. -/
noncomputable def cirFullTranslatedBochnerSpatialForm (a b c L q : W) (d : ℝ) : S :=
  bochnerFormPrecompose R (cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q d)+
    bochnerFormPrecompose P (cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q d)

@[simp]
theorem cirFullTranslatedBochnerSpatialForm_zero (a b c L q : W) :
    cirFullTranslatedBochnerSpatialForm hν hr ξ j a b c L q 0 =
      cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q := rfl

/-- Each component of the translated full form has the physical shift identity. -/
theorem cirFullTranslatedBochnerSpatialForm_intertwines (a b c L q : W) (d : ℝ) :
    ∀ᵐ t ∂τ, (cirFullTranslatedBochnerSpatialForm hν hr ξ j a b c L q d t).comp (U d) =
      (Q d).comp (cirFullTranslatedBochnerSpatialForm hν hr ξ j a b c L q 0 t) := by
  let A (b₀ : Bool) := cirBochnerTranslatedSpatialForm hν hr ξ j false b₀ a b c L 0 q
  have hC : (R).comp (U d) = (U d).comp R := cirClosedConstantCenter_comp_priceShift hν hr j d false
  have hP : (P).comp (U d) = (U d).comp P := cirClosedConstantMeanLift_comp_priceShift hν hr j d false
  have hA (b₀ : Bool) : ∀ᵐ t ∂τ, (A b₀ d t).comp (U d) = (Q d).comp (A b₀ 0 t) :=
    cirBochnerTranslatedSpatialForm_intertwines hν hr ξ j false b₀ a b c L 0 q d
  exact bochnerFormAdd_intertwines (U d) (Q d) _ _ _ _
    (bochnerFormPrecompose_intertwines R (U d) (Q d) hC (A true d) (A true 0) (hA true))
    (bochnerFormPrecompose_intertwines P (U d) (Q d) hP (A false d) (A false 0) (hA false))

/-- The full form has the finite differentiability of the five price coefficient orbits. -/
theorem contDiff_cirFullTranslatedBochnerSpatialForm (a b c L q : W) (n : ℕ)
    (h : ∀ b₀ ∈ ({a,b,c,L,q} : Set W), ContDiff ℝ n (fun d => C d b₀)) :
    ContDiff ℝ n (cirFullTranslatedBochnerSpatialForm hν hr ξ j a b c L q) := by
  have hZero : ContDiff ℝ n (fun d => C d (0 : W)) := by
    simpa only [map_zero] using (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0 : W)))
  have hCoeff : ∀ b₀ ∈ ({a,b,c,L,0,q} : Set W), ContDiff ℝ n (fun d => C d b₀) := by
    intro b₀ hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact hZero
    · exact h _ (by simp)
  let A (b₀ : Bool) := cirBochnerTranslatedSpatialForm hν hr ξ j false b₀ a b c L 0 q
  have hs (b₀ : Bool) : ContDiff ℝ n (A b₀) :=
    contDiff_cirBochnerTranslatedSpatialForm hν hr ξ j false b₀ a b c L 0 q n hCoeff
  let M₀ : S →L[ℝ] S := bochnerFormPrecompose R
  let M₁ : S →L[ℝ] S := bochnerFormPrecompose P
  have h₀ : ContDiff ℝ n (fun d => M₀ (A true d)) := M₀.contDiff.comp (hs true)
  have h₁ : ContDiff ℝ n (fun d => M₁ (A false d)) := M₁.contDiff.comp (hs false)
  change ContDiff ℝ n (fun d => M₀ (A true d)+M₁ (A false d))
  exact h₀.add h₁

end DufetelleMath.MathematicalFinance
