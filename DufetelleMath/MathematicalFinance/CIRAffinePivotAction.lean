/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMeasurablePivotAction
import DufetelleMath.MathematicalFinance.CIRLocalFormVariation
import Foundations.Analysis.AffinePivotFamily

/-! Frozen CIR actions depend analytically on affine horizontal coefficients. -/

open TopologicalSpace Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirAnalyticActionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAnalyticActionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "U" => (Lp V 2 τ : Type)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "D" => (U →L[ℝ] F)

local notation "Loc" => cirLocalSpatialForm hν hr ξ j heavy
local notation "Form[" a "," b "," c "," L "," σ "," q "]" =>
  fun t : ℝ => Loc (a t) (b t) (c t) (L t) (σ t) (q t)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j heavy

local notation "W" => (B × B × B)
local notation "Flux" => cirLocalHorizontalFluxCoefficientMap hν hr j heavy
local notation "K" => cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy Flux
local notation "A[" b "," L "," σ "," q "]" =>
  fun t : ℝ => Loc (b t).1 (b t).2.1 (b t).2.2 (L t) (σ t) (q t)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine dependence of the horizontal triple suffices. The other
three fields are held fixed and can vary measurably with time. -/
theorem exists_cirAffinePivotAction (b : E → ℝ → W) (L σ q : ℝ → B)
    (d : ℝ → E →L[ℝ] W)
    (hm : ∀ x, Field (fun t => (b x t).1) ∧ Field (fun t => (b x t).2.1) ∧
      Field (fun t => (b x t).2.2)) (hL : Field L) (hσ : Field σ) (hq : Field q)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hb : ∀ᵐ t ∂τ, ‖b 0 t‖ ≤ M ∧ ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M ∧ ‖q t‖ ≤ M)
    (hd : ∀ x, ∀ᵐ t ∂τ, b x t-b 0 t = d t x ∧ ‖d t x‖ ≤ C*‖x‖) :
    ∃ X : E → D, (∀ x, RepresentsPivotAction (X x) A[b x,L,σ,q]) ∧
      (∀ x, ‖X x-X 0‖ ≤ K M*C*‖x‖) ∧ ∀ x, AnalyticAt ℝ X x := by
  have hK := cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j heavy Flux hM
  let G := fun t => (cirLocalFormVariation hν hr j heavy (L t)).comp (d t)
  refine exists_affine_pivotAction (fun x => A[b x,L,σ,q]) G ?_ ?_ (mul_nonneg hK hC) ?_
  · intro x
    refine exists_cirMeasurablePivotAction hν hr ξ j heavy
      (fun t => (b x t).1) (fun t => (b x t).2.1) (fun t => (b x t).2.2) L σ q
      (hm x).1 (hm x).2.1 (hm x).2.2 hL hσ hq (M := M+C*‖x‖) ?_
    refine (hb.and (hd x)).mono fun t ht => ?_
    have hle : M ≤ M+C*‖x‖ := le_add_of_nonneg_right (mul_nonneg hC (norm_nonneg _))
    refine ⟨?_,ht.1.2.1.trans hle,ht.1.2.2.1.trans hle,ht.1.2.2.2.trans hle⟩
    change ‖b x t‖ ≤ _
    have he : b x t = b 0 t + d t x := by
      exact (sub_eq_iff_eq_add.mp ht.2.1).trans (add_comm _ _)
    exact (congrArg norm he).trans_le ((norm_add_le _ _).trans (add_le_add ht.1.1 ht.2.2))
  · intro x
    refine (hd x).mono fun t ht => ?_
    exact (cirLocalFormVariation_sub hν hr ξ j heavy (b x t) (b 0 t) (L t) (σ t) (q t)).trans
      (congrArg (cirLocalFormVariation hν hr j heavy (L t)) ht.1)
  · intro x
    refine (hb.and (hd x)).mono fun t ht => ?_
    have he := (cirLocalFormVariation_sub hν hr ξ j heavy (b x t) (b 0 t) (L t) (σ t) (q t)).trans
      (congrArg (cirLocalFormVariation hν hr j heavy (L t)) ht.2.1)
    refine (congrArg norm he).trans_le ?_
    refine (norm_cirLocalFormVariation_le hν hr ξ j heavy (d t x) (L t) hM ht.1.2.1).trans ?_
    exact (mul_le_mul_of_nonneg_left ht.2.2 hK).trans_eq (mul_assoc _ _ _).symm

end DufetelleMath.MathematicalFinance
