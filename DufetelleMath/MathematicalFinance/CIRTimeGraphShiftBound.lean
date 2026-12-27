/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceWeakGraphLimit
import Foundations.Analysis.ComplementarySectionNorms
import DufetelleMath.MathematicalFinance.CIRTimeGraphTranslationGroup
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Local uniform bounds for price translations and weak compactness in a time graph. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 40000
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Weak limits of both coordinates are weak limits against all continuous
linear forms on a submodule of the product. -/
theorem tendsto_dual_submodule_prod_of_coordinates {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ (X × Y)) (u : ℕ → S) (v : S)
    (h₁ : ∀ L : X →L[ℝ] ℝ, Tendsto (fun n => L (u n).val.1) atTop (𝓝 (L v.val.1)))
    (h₂ : ∀ L : Y →L[ℝ] ℝ, Tendsto (fun n => L (u n).val.2) atTop (𝓝 (L v.val.2)))
    (L : S →L[ℝ] ℝ) : Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
  obtain ⟨F, hF, _⟩ := exists_extension_norm_eq S L
  let P := F.comp (ContinuousLinearMap.inl ℝ X Y)
  let Q := F.comp (ContinuousLinearMap.inr ℝ X Y)
  have he (x : S) : P x.val.1 + Q x.val.2 = L x := by
    change F (x.val.1, 0) + F (0, x.val.2) = L x
    rw [← map_add, show (x.val.1, (0 : Y)) + ((0 : X), x.val.2) = x.val by ext <;> simp]
    exact hF x
  simpa only [he] using (h₁ P).add (h₂ Q)

/-- A bounded zero-trace sequence has a subsequence converging against every
continuous linear functional of the graph. The original bound is preserved. -/
theorem exists_zeroTraceTimeGraph_subseq_weak_dual_of_norm_le
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    [SeparableSpace (Lp X 2 μ)] [SeparableSpace (Lp Y 2 μ)]
    (J : X →L[ℝ] Y) (a : ℝ) (g : ℕ → zeroTraceTimeGraph (μ := μ) J a)
    {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C) :
    ∃ G : zeroTraceTimeGraph (μ := μ) J a, ‖G‖ ≤ C ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ L : zeroTraceTimeGraph (μ := μ) J a →L[ℝ] ℝ,
          Tendsto (fun n => L (g (k n))) atTop (𝓝 (L G)) := by
  obtain ⟨G,hG,k,hk,h₁,h₂⟩ := exists_zeroTraceTimeGraph_subseq_weak_of_norm_le J a g hC
  exact ⟨G,hG,k,hk,tendsto_dual_submodule_prod_of_coordinates
    (zeroTraceTimeGraph (μ := μ) J a) (fun n => g (k n)) G h₁ h₂⟩

private theorem norm_precompDual_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : X →L[ℝ] X) {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, ‖W v‖ ≤ B * ‖v‖) :
    ‖(ContinuousLinearMap.compL ℝ X X ℝ).flip W‖ ≤ B := by
  have hw := W.opNorm_le_bound hB h
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun L => ?_
  change ‖L.comp W‖ ≤ _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left hw (norm_nonneg L)).trans_eq (mul_comm _ _))

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- A common majorant on all localization centers and all time horizons. -/
noncomputable def cirZeroTracePriceShiftBudget (ν rate : ℝ) (heavy : Bool) (R : ℝ) :=
  max (Real.exp (R/2))
    ((3 * Real.exp R + Real.sqrt (rate/ν) *
      Real.sqrt (2*(if heavy then ν+1 else ν)/rate+4/rate^2) *
      (Real.exp R * R)) * Real.exp (R/2))

theorem cirZeroTracePriceShiftBudget_pos (ν rate : ℝ) (heavy : Bool) (R : ℝ) :
    0 < cirZeroTracePriceShiftBudget ν rate heavy R :=
  (Real.exp_pos (R/2)).trans_le (le_max_left _ _)

private theorem cirZeroTracePriceShiftBudget_mono (ν rate : ℝ) (heavy : Bool)
    {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    cirZeroTracePriceShiftBudget ν rate heavy r ≤ cirZeroTracePriceShiftBudget ν rate heavy R := by
  have h : 0 ≤ R := hr.trans hR
  unfold cirZeroTracePriceShiftBudget
  gcongr

noncomputable local instance cirShiftBoundGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirShiftBoundGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "P[" t "]" => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j t heavy
local notation "Q[" t "]" => cirClosedEnergyGraph_priceShiftDual hν hr j t heavy
local notation "W[" t "]" => cirClosedEnergyGraph_priceShiftAdjoint hν hr j t heavy

/-- Both coordinates of the time graph are uniformly controlled on every
bounded interval of price translations. -/
theorem norm_cirZeroTracePriceShift_le {R t : ℝ} (ht : |t| ≤ R) :
    ‖cirZeroTracePriceShift (T := T) hν hr j heavy t‖ ≤
      cirZeroTracePriceShiftBudget ν rate heavy R := by
  refine (norm_zeroTraceTimeGraphMap_le (μ := τ) J J 0 (P[t]) (Q[t])
    (hilbertPivotMass_comp_cirPriceShift hν hr j t heavy)).trans ?_
  refine le_trans ?_ (cirZeroTracePriceShiftBudget_mono ν rate heavy (abs_nonneg t) ht)
  apply max_le_max
  · exact (P[t]).opNorm_le_bound (Real.exp_nonneg _)
      (cirClosedEnergyGraph_priceShift_norm_le (lt_trans zero_lt_one hν) hr j t heavy)
  · exact norm_precompDual_le (W[t]) (by positivity)
      (cirClosedEnergyGraph_priceShiftAdjoint_norm_le hν hr j t heavy)

/-- Local boundedness in operator norm for the full price translation group. -/
theorem exists_norm_cirZeroTracePriceShift_le (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ R →
      ‖cirZeroTracePriceShift (T := T) hν hr j heavy t‖ ≤ C :=
  ⟨cirZeroTracePriceShiftBudget ν rate heavy R, cirZeroTracePriceShiftBudget_pos _ _ _ _,
    fun _ ht => norm_cirZeroTracePriceShift_le hν hr j heavy ht⟩

end DufetelleMath.MathematicalFinance
