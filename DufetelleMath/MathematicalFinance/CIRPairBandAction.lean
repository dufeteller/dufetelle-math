/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarBandAction

/-! Synchronized observation of two analytic relative scalar fields. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

theorem hasCIRBandAction_of_pair
    {a Q C N κ β ε : ℝ} {q c r : Θ → ℝ → ℝ}
    (h : HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ j a Q C κ ε)
    {ι : I → Θ} (hι : Measurable ι) (f d : E → I × ℝ → ℝ)
    (hf : ∀ θ : ℝ → I, Measurable θ → HasCIRScalarFrozenData μe f d K θ)
    (w p : D → E) {x : D} (hw : AnalyticAt ℝ w x) (hp : AnalyticAt ℝ p x)
    (he : max ‖w x‖ ‖p x‖ ≤ cirIncrementJetTolerance ε) :
    HasCIRBandAction (ν := ν) (rate := rate) j
      (fun y i => IsCIRBandTimeForm hν hr ξ j a (q (ι i)) (c (ι i)) (r (ι i))
        (fun z => f (w y) (i,z)) (fun z => d (w y) (i,z)) (fun z => f (p y) (i,z)))
      x (κ/2) (2*β) := by
  exact hasCIRBandAction_of_scalar hν hr ξ j h hs hι f d hf (fun y => (w y,p y)) (hw.prod hp) he

end DufetelleMath.MathematicalFinance
