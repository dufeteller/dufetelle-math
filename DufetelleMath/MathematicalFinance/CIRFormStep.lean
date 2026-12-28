/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStep

/-! Positive evolution for a light energy band with a uniquely specified form. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable (ν rate j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "Op" => (H →L[ℝ] H)

/-- The form on the translated interval is prescribed at the original date. -/
def IsCIRFormStep (P : ℝ → Y → Prop) (s t : ℝ) (Z : Op) : Prop :=
  ∃ (hst : s ≤ t) (X : B[t-s]) (A : ℝ → Y),
    IsPivotActionTerminal (sub_nonneg.mpr hst) S X Z ∧ RepresentsPivotAction X A ∧
    ∀ x, P (s+x) (A x)

section Steps

variable {s t u : ℝ}

theorem IsCIRFormStep.unique {P : ℝ → Y → Prop} (hP : ∀ t A B, P t A → P t B → A = B)
    {Z Z' : Op} (h : IsCIRFormStep ν rate j P s t Z) (h' : IsCIRFormStep ν rate j P s t Z') : Z = Z' := by
  obtain ⟨_,X,A,ha⟩ := h
  obtain ⟨_,X',A',ha'⟩ := h'
  exact ha.1.unique ha'.1 ha.2.1 ha'.2.1 (ae_of_all _ fun x =>
    hP _ _ _ (ha'.2.2 x) (ha.2.2 x))

theorem IsCIRFormStep.diagonal {P : ℝ → Y → Prop} {Z : Op} (h : IsCIRFormStep ν rate j P s s Z) :
    Z = ContinuousLinearMap.id ℝ H := by
  obtain ⟨_,X,A,ha⟩ := h
  exact ha.1.zero (sub_self s)

/-- Uniqueness identifies both translated restrictions with the original form. -/
theorem IsCIRFormStep.compose {P : ℝ → Y → Prop} (hP : ∀ t A B, P t A → P t B → A = B)
    {Z Z₁ Z₂ : Op} (h : IsCIRFormStep ν rate j P s u Z) (h₁ : IsCIRFormStep ν rate j P s t Z₁)
    (h₂ : IsCIRFormStep ν rate j P t u Z₂) : Z₂.comp Z₁ = Z := by
  obtain ⟨_,X,A,ha⟩ := h
  obtain ⟨_,X₁,A₁,ha₁⟩ := h₁
  obtain ⟨_,X₂,A₂,ha₂⟩ := h₂
  refine ha.1.compose ha₁.1 ha₂.1 ha.2.1 ha₁.2.1 ha₂.2.1 (by ring)
    (ae_of_all _ fun x => hP _ _ _ (ha₁.2.2 x) (ha.2.2 x)) ?_
  refine ae_of_all _ fun x => ?_
  have hshift := ha.2.2 (t-s+x)
  rw [show s+(t-s+x) = t+x by ring] at hshift
  exact hP _ _ _ (ha₂.2.2 x) hshift

end Steps

/-- Select the positive terminal operators simultaneously. On every ordered
interval this evolution agrees with any realization of the prescribed form. -/
theorem exists_cirFormEvolution (P : ℝ → Y → Prop)
    (hP : ∀ t A B, P t A → P t B → A = B)
    (he : ∀ s t, s ≤ t → ∃ A, IsCIRFormStep ν rate j P s t A ∧
      ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ A v z) :
    ∃ Z : ℝ → ℝ → Op,
      (∀ s t, s ≤ t → IsCIRFormStep ν rate j P s t (Z s t)) ∧
      (∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z s t v z) ∧
      (∀ s, Z s s = ContinuousLinearMap.id ℝ H) ∧
      (∀ s t u, s ≤ t → t ≤ u → (Z t u).comp (Z s t) = Z s u) ∧
      (∀ s t (A : Op), IsCIRFormStep ν rate j P s t A → A = Z s t) := by
  classical
  let Z (s t : ℝ) : Op := if hst : s ≤ t then (he s t hst).choose else 0
  have hz (s t : ℝ) (hst : s ≤ t) : IsCIRFormStep ν rate j P s t (Z s t) ∧
      ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z s t v z := by
    dsimp only [Z]
    rw [dite_eq_left hst]
    exact (he s t hst).choose_spec
  refine ⟨Z,fun s t hst => (hz s t hst).1,fun s t hst => (hz s t hst).2,?_,?_,?_⟩
  · exact fun s => IsCIRFormStep.diagonal ν rate j (hz s s le_rfl).1
  · exact fun s t u hst htu => IsCIRFormStep.compose ν rate j hP (hz s u (hst.trans htu)).1
      (hz s t hst).1 (hz t u htu).1
  · exact fun s t A ha => IsCIRFormStep.unique ν rate j hP ha (hz s t ha.choose).1

end DufetelleMath.MathematicalFinance
