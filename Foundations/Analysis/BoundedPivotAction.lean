/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MeasurablePivotForm

/-! The bounded time-space operator associated with weakly measurable forms. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)

/-- No two actions can induce the same time-slice pairing on every path. -/
theorem RepresentsPivotAction.unique {a : ℝ → V →L[ℝ] Y} {L M : B}
    (h : RepresentsPivotAction L a) (h' : RepresentsPivotAction M a) : L = M := by
  ext u : 1
  exact Lp.ext (((h u).and (h' u)).mono fun _ ht => ht.1.trans ht.2.symm)

/-- The operator norm is controlled by the uniform bound for spatial forms. -/
theorem RepresentsPivotAction.norm_le {a : ℝ → V →L[ℝ] Y} {L : B}
    (h : RepresentsPivotAction L a) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂τ, ‖a t‖ ≤ M) : ‖L‖ ≤ M := by
  refine L.opNorm_le_bound hM fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h u,hb] with t ht he
  rw [ht]
  exact ((a t).le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

variable [CompleteSpace V] [SeparableSpace V]

/-- Existence in the time L² spaces, from scalar measurability and the
essential bound for the spatial forms. -/
theorem exists_pivotAction_of_measurable (a : ℝ → V →L[ℝ] Y)
    (ha : ∀ v w, Measurable (fun t => a t v w)) {M : ℝ} (hb : ∀ᵐ t ∂τ, ‖a t‖ ≤ M) :
    ∃ L : B, RepresentsPivotAction L a := by
  have hm (u : U) : MemLp (fun t => a t (u t)) 2 τ := by
    refine (Lp.memLp u).of_le_mul (c := M)
      (stronglyMeasurable_form_apply a ha (Lp.stronglyMeasurable u)).aestronglyMeasurable ?_
    exact hb.mono fun t ht => ((a t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  let C (u : U) : F := (hm u).toLp _
  have he (u : U) : ∀ᵐ t ∂τ, C u t = a t (u t) := (hm u).coeFn_toLp
  let L : U →ₗ[ℝ] F :=
    { toFun := C
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [he (u+v),he u,he v,Lp.coeFn_add u v,Lp.coeFn_add (C u) (C v)]
          with t hab hu hv h₁ h₂
        rw [hab,h₂,h₁,Pi.add_apply,Pi.add_apply,hu,hv,map_add]
      map_smul' := by
        intro c u
        change C (c • u) = c • C u
        apply Lp.ext
        filter_upwards [he (c • u),he u,Lp.coeFn_smul c u,Lp.coeFn_smul c (C u)] with t hc hu h₁ h₂
        rw [hc,h₂,h₁,Pi.smul_apply,Pi.smul_apply,hu,map_smul] }
  have hn (u : U) : ‖L u‖ ≤ M * ‖u‖ := by
    change ‖C u‖ ≤ M * ‖u‖
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [he u,hb] with t ht ht'
    rw [ht]
    exact ((a t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
  exact ⟨L.mkContinuous M hn,he⟩

end DufetelleMath.Analysis
