/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandTimeForm
import DufetelleMath.MathematicalFinance.CIRPerturbedMarkedAdjoint

/-! Analytic reference and variation on all measurable pricing schedules. -/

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

/-- Analytic interval actions whose representatives satisfy a specified
condition at each selected time. The margin is uniform over the clock. -/
def HasCIRBandAction (P : Pred) (x : D) (κ k : ℝ) : Prop :=
  ∀ (T : ℝ) (θ : ℝ → I), Measurable θ →
    ∃ L : D → B[T], AnalyticAt ℝ L x ∧ IsCIRLocalPivotAction j false (L x) κ k ∧
      ∀ y, ∃ A : ℝ → Y, RepresentsPivotAction (L y) A ∧ ∀ t, P y (θ t) (A t)

/-- Full spatial perturbation with a schedule-independent cost. -/
def HasCIRBandCorrection (P : Pred) (x : D) (δ : ℝ) : Prop :=
  ∀ (T : ℝ) (θ : ℝ → I), Measurable θ →
    ∃ A : ℝ → D → Y, HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j A x δ ∧
      ∀ t y, P y (θ t) (A t y)

/-- The two contributions use the same market and sampling date. -/
def IsCIRFormSum (P Q : Pred) (x : D) (i : I) (A : Y) : Prop :=
  ∃ L R : Y, A = L+R ∧ P x i L ∧ Q x i R

local notation "Ref" => HasCIRBandAction (ν := ν) (rate := rate) j
local notation "Var" => HasCIRBandCorrection (ν := ν) (rate := rate) j
local notation "Sum" => IsCIRFormSum (ν := ν) (rate := rate) j

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I] in
theorem IsCIRFormSum.unique {P Q : Pred} {x : D} {i : I}
    (hP : ∀ A B, P x i A → P x i B → A = B) (hQ : ∀ A B, Q x i A → Q x i B → A = B)
    {A B : Y} (hA : Sum P Q x i A) (hB : Sum P Q x i B) : A = B := by
  obtain ⟨L,R,rfl,hL,hR⟩ := hA
  obtain ⟨U,W₀,rfl,hU,hW⟩ := hB
  cases hP _ _ hL hU
  cases hQ _ _ hR hW
  rfl

theorem HasCIRBandCorrection.add {P Q : Pred} {x : D} {δ ε : ℝ}
    (h : Var P x δ) (k : Var Q x ε) : Var (Sum P Q) x (δ+ε) := by
  intro T θ hθ
  obtain ⟨A,hA,hP⟩ := h T θ hθ
  obtain ⟨B₀,hB,hQ⟩ := k T θ hθ
  exact ⟨_,HasCIRAnalyticLocalCurrent.add j hA hB,fun t y => ⟨_,_,rfl,hP t y,hQ t y⟩⟩

end DufetelleMath.MathematicalFinance
