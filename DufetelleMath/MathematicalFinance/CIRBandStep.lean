/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandTimeForm

/-! Composition of the physical interval operators with the same frozen fields. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Op" => (H →L[ℝ] H)

variable {a s t u : ℝ} {q c r w d p : ℝ → ℝ → ℝ}

/-- Terminal operator on the interval [s,t]. The physical fields are
specified in the original time coordinate, before translation. -/
def IsCIRBandStep (a : ℝ) (q c r w d p : Path) (s t : ℝ) (Z : Op) : Prop :=
  ∃ (hst : s ≤ t) (X : B[t-s]) (A : ℝ → Y),
    IsPivotActionTerminal (sub_nonneg.mpr hst) S X Z ∧ RepresentsPivotAction X A ∧
    ∀ x, IsCIRBandTimeForm hν hr ξ j a (q (s+x)) (c (s+x)) (r (s+x))
      (w (s+x)) (d (s+x)) (p (s+x)) (A x)

local notation "Step" => IsCIRBandStep hν hr ξ j a q c r w d p

theorem IsCIRBandStep.unique {Z Z' : Op}
    (h : Step s t Z) (h' : Step s t Z') : Z = Z' := by
  refine h.elim fun _ hX => hX.elim fun X hA => hA.elim fun A ha =>
    h'.elim fun _ hY => hY.elim fun X' hA' => hA'.elim fun A' ha' => ?_
  exact ha.1.unique ha'.1 ha.2.1 ha'.2.1 (ae_of_all _ fun x =>
    IsCIRBandTimeForm.unique hν hr ξ j (ha'.2.2 x) (ha.2.2 x))

theorem IsCIRBandStep.diagonal {Z : Op} (h : Step s s Z) :
    Z = ContinuousLinearMap.id ℝ H := by
  refine h.elim fun _ hX => hX.elim fun X hA => hA.elim fun A ha => ?_
  exact ha.1.zero (sub_self s)

/-- The three operators may be constructed independently. Their forms
agree after time translation by uniqueness of the physical fields. -/
theorem IsCIRBandStep.compose {Z Z₁ Z₂ : Op}
    (h : Step s u Z) (h₁ : Step s t Z₁) (h₂ : Step t u Z₂) : Z₂.comp Z₁ = Z := by
  refine h.elim fun _ hX => hX.elim fun X hA => hA.elim fun A ha =>
    h₁.elim fun _ hY => hY.elim fun X₁ hB => hB.elim fun A₁ ha₁ =>
    h₂.elim fun _ hZ => hZ.elim fun X₂ hC => hC.elim fun A₂ ha₂ => ?_
  refine ha.1.compose ha₁.1 ha₂.1 ha.2.1 ha₁.2.1 ha₂.2.1 (by ring)
    (ae_of_all _ fun x => IsCIRBandTimeForm.unique hν hr ξ j (ha₁.2.2 x) (ha.2.2 x)) ?_
  refine ae_of_all _ fun x => ?_
  have hshift := ha.2.2 (t-s+x)
  rw [show s+(t-s+x) = t+x by ring] at hshift
  exact IsCIRBandTimeForm.unique hν hr ξ j (ha₂.2.2 x) hshift

end DufetelleMath.MathematicalFinance
