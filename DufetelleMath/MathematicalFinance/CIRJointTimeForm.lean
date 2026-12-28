/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandAction
import DufetelleMath.MathematicalFinance.CIRJointIncrementAction

/-! The two-dimensional current on a selected time slice. -/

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

local notation "J" => cirJointCurrentForm hν hr j
local notation "P" => (ℝ → ℝ)
local notation "U" => (Z₀ → ℝ)
local notation "Inc" => IsCIRJointIncrement (ν := ν) (rate := rate) j

/-- All four product coefficients and the reference score are fixed
before any choice of representatives in the bounded function space. -/
def IsCIRJointTimeForm (a : ℝ) (q c d w w' p p' : P) (b e k l : U) (X : Y) : Prop :=
  ∃ A B₀ C G L : F, X = J A B₀ C G L ∧ Inc a q c d w w' p p' b e k l A B₀ C G ∧
    ∀ᵐ z ∂μe, L z = cirPriceBandScore j z.1 - q z.1

theorem IsCIRJointTimeForm.unique {a : ℝ} {q c d w w' p p' : P} {b e k l : U} {X X' : Y}
    (h : IsCIRJointTimeForm hν hr j a q c d w w' p p' b e k l X)
    (h' : IsCIRJointTimeForm hν hr j a q c d w w' p p' b e k l X') : X = X' := by
  obtain ⟨A,B₀,C,G,L,rfl,hI,hL⟩ := h
  obtain ⟨A',B',C',G',L',rfl,hI',hL'⟩ := h'
  have hu := hI.and hI'
  have ha : A = A' := Lp.ext (hu.mono fun _ hz => hz.1.1.trans hz.2.1.symm)
  have hb : B₀ = B' := Lp.ext (hu.mono fun _ hz => hz.1.2.1.trans hz.2.2.1.symm)
  have hc : C = C' := Lp.ext (hu.mono fun _ hz => hz.1.2.2.1.trans hz.2.2.2.1.symm)
  have hd : G = G' := Lp.ext (hu.mono fun _ hz => hz.1.2.2.2.trans hz.2.2.2.2.symm)
  have hl : L = L' := Lp.ext ((hL.and hL').mono fun _ hz => hz.1.trans hz.2.symm)
  rw [ha,hb,hc,hd,hl]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "R" => (Θ → P)
local notation "Sc" => (D → Θ → P)
local notation "M" => (D → Θ → U)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false

/-- Select the reference score and retain its original uniform bound. -/
def HasCIRBandScore (q : R) (K : ℝ) : Prop :=
  ∀ (T : ℝ) (θ : ℝ → Θ), Measurable θ → ∃ L : ℝ → F,
    Field L ∧ (∀ᵐ t ∂τ[T], ‖L t‖ ≤ K) ∧
    ∀ t, ∀ᵐ z ∂μe, L t z = cirPriceBandScore j z.1 - q (θ t) z.1

theorem HasCIRFrozenBand.score {a Q C N κ β : ℝ} {q c r : Θ → ℝ → ℝ}
    (h : HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β)
    {T₁ : ℝ} {ι : Icc (0 : ℝ) T₁ → Θ} (hι : Measurable ι) :
    HasCIRBandScore (ν := ν) (rate := rate) j (q ∘ ι) (cirLightProfileBudget a Q C) := by
  intro T θ hθ
  obtain ⟨b,L,R₀,hr₀,he⟩ := h T _ (hι.comp hθ)
  exact ⟨L,hr₀.2.1,hr₀.2.2.2.2.2.2.2.mono fun _ ht => ht.2.1,
    fun t => (he t).mono fun _ hz => hz.2.2.2.1⟩

theorem HasCIRJointIncrementAction.bandCorrection {a K δ : ℝ} {q c d : R}
    {w w' p p' : Sc} {b e k l : M} {x : D}
    (h : HasCIRJointIncrementAction j hν hr a q c d w w' p p' b e k l x K δ)
    (hs : HasCIRBandScore (ν := ν) (rate := rate) j q K) :
    HasCIRBandCorrection (ν := ν) (rate := rate) j
      (fun y i => IsCIRJointTimeForm hν hr j a (q i) (c i) (d i)
        (w y i) (w' y i) (p y i) (p' y i) (b y i) (e y i) (k y i) (l y i)) x δ := by
  intro T θ hθ
  obtain ⟨L,hL,hb,he⟩ := hs T θ hθ
  obtain ⟨A,B₀,C,G,hI,hA⟩ := h T θ hθ L hL hb
  exact ⟨_,hA,fun t y => ⟨_,_,_,_,_,rfl,hI t y,he t⟩⟩

end DufetelleMath.MathematicalFinance
