/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFormAdjoint

/-! Stability of the marked adjoint under spatial corrections small before selection of a grid. -/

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

local notation "Ref" => HasCIRBandAction (ν := ν) (rate := rate) j
local notation "Var" => HasCIRBandCorrection (ν := ν) (rate := rate) j
local notation "Sum" => IsCIRFormSum (ν := ν) (rate := rate) j

local notation "Adj" => HasCIRFormAdjoint (ν := ν) (rate := rate) j

/-- Each tolerance works for all step lengths and all selections on one
neighborhood of the reference. -/
def HasCIRSmallBandCorrection (P : Pred) (x : D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∃ δ, δ ≤ ε ∧ Var P y δ

local notation "Small" => HasCIRSmallBandCorrection (ν := ν) (rate := rate) j

theorem HasCIRSmallBandCorrection.add {P Q : Pred} {x : D}
    (h : Small P x) (g : Small Q x) : Small (Sum P Q) x := by
  intro ε hε
  refine ((h _ (half_pos hε)).and (g _ (half_pos hε))).mono fun y hy => ?_
  obtain ⟨δ,hδ,hP⟩ := hy.1
  obtain ⟨η,hη,hQ⟩ := hy.2
  exact ⟨δ+η,(add_le_add hδ hη).trans_eq (add_halves ε),HasCIRBandCorrection.add j hP hQ⟩

/-- Terminal maps depend analytically on the market. At a given time
every admissible realization of the physical form is identical. -/
def HasCIRUniqueFormAdjoint (P : Pred) (x : D) : Prop :=
  Adj P x ∧ ∀ i A B₀, P x i A → P x i B₀ → A = B₀

include hν hr in
theorem HasCIRSmallBandCorrection.adjoint {P Q : Pred} {x : D} {κ k : ℝ}
    (hκ : 0 < κ) (hk : 0 ≤ k) (h : ∀ᶠ y in 𝓝 x, Ref P y κ k)
    (g : Small Q x)
    (hu : ∀ y i A B₀, P y i A → P y i B₀ → A = B₀)
    (hv : ∀ y i A B₀, Q y i A → Q y i B₀ → A = B₀) :
    ∀ᶠ y in 𝓝 x, HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) j (Sum P Q) y := by
  refine (h.and (g _ (half_pos hκ))).mono fun y hy => ?_
  obtain ⟨δ,hδ,hQ⟩ := hy.2
  exact ⟨HasCIRBandAction.perturbedAdjoint hν hr j hy.1 hQ (hδ.trans_lt (half_lt_self hκ)) hk,
    fun i _ _ => IsCIRFormSum.unique j (hu y i) (hv y i)⟩

end DufetelleMath.MathematicalFinance
