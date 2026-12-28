/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFormAdjoint
import DufetelleMath.MathematicalFinance.CIRFormStep

/-! One positive evolution for every schedule with uniquely specified time forms. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "F" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (F × F × F)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z₀" => (ℝ × ℝ)
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I]
local notation "Pred" => (D → I → Y → Prop)

local notation "Op" => (H →L[ℝ] H)
local notation "Adj" => HasCIRFormAdjoint (ν := ν) (rate := rate) j

/-- The constant mark one detects positivity of the unmarked evolution. -/
theorem HasCIRFormAdjoint.positiveStep {P : Pred} {y₀ : D}
    (h : Adj P y₀) {θ : ℝ → I} (hθ : Measurable θ) {s t : ℝ} (hst : s ≤ t) :
    ∃ Z : Op, IsCIRFormStep ν rate j (fun u => P y₀ (θ u)) s t Z ∧
      ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z v z := by
  let m := fun (_ : Fin 1) (_ : Z₀) => (1 : ℝ)
  have hm (i) : Measurable (m i) := measurable_const
  have hb (i) : ∀ᵐ z ∂μe, ‖m i z‖ ≤ 1 := ae_of_all _ fun _ => norm_one.le
  let θ' := fun (_ : Fin 1) (u : ℝ) => θ (s+u)
  have hmθ (i) : Measurable (θ' i) := hθ.comp (measurable_const.add measurable_id)
  have hi : AnalyticAt ℝ (fun _ : D => (0 : H)) y₀ := analyticAt_const
  have hh := h (fun _ : Fin 1 => t-s) (fun _ => sub_nonneg.mpr hst) θ' hmθ m
    (M := fun _ => 1) hm hb 0 hi
  refine hh.elim fun X hX => hX.elim fun Z hZ => ⟨Z 0 y₀,?_,?_⟩
  · exact (hZ.1 0 y₀).elim fun A hA =>
      ⟨hst,X 0 y₀,A,hZ.2.1.self_of_nhds 0,hA.1,hA.2⟩
  intro v hv
  have he := hZ.2.2.2 (fun _ => zero_le_one) (fun _ => ae_of_all _ fun _ => zero_le_one) v hv
  simp only [List.ofFn_succ,List.ofFn_zero,markedLinearPropagation,List.foldl_cons,List.foldl_nil] at he
  have h₁ := boundedRealLpMultiplier_ae (hm 0).aestronglyMeasurable (hb 0) (Z 0 y₀ v)
  exact (he.and h₁).mono fun z hz => hz.1.trans_eq (hz.2.trans (one_mul _))

theorem HasCIRFormAdjoint.evolution {P : Pred} {x : D} (h : Adj P x)
    (hu : ∀ i A B₀, P x i A → P x i B₀ → A = B₀) {θ : ℝ → I} (hθ : Measurable θ) :
    ∃ Z : ℝ → ℝ → Op,
      (∀ s t, s ≤ t → IsCIRFormStep ν rate j (fun u => P x (θ u)) s t (Z s t)) ∧
      (∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z s t v z) ∧
      (∀ s, Z s s = ContinuousLinearMap.id ℝ H) ∧
      (∀ s t u, s ≤ t → t ≤ u → (Z t u).comp (Z s t) = Z s u) ∧
      (∀ s t (A : Op), IsCIRFormStep ν rate j (fun u => P x (θ u)) s t A → A = Z s t) := by
  exact exists_cirFormEvolution ν rate j (fun u => P x (θ u)) (fun u => hu (θ u))
    (fun _ _ hst => HasCIRFormAdjoint.positiveStep j h hθ hst)

end DufetelleMath.MathematicalFinance
