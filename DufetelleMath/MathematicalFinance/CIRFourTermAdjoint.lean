/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallBandCorrection

/-! Composition of the reference with three identifiable analytic variations. -/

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

local notation "Small" => HasCIRSmallBandCorrection (ν := ν) (rate := rate) j

def IsCIRSingleTimeForm (P : Pred) : Prop :=
  ∀ y i A B₀, P y i A → P y i B₀ → A = B₀

local notation "OneForm" => IsCIRSingleTimeForm (ν := ν) (rate := rate) j

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I] in
theorem IsCIRSingleTimeForm.add {P Q : Pred} (h : OneForm P) (k : OneForm Q) :
    OneForm (Sum P Q) :=
  fun y i _ _ => IsCIRFormSum.unique j (h y i) (k y i)

/-- The reference, relative covariance term, additive covariance term
and factor term all use one spatial form on each time slice. -/
def IsCIRFourTermForm (P Q R G : Pred) : Pred := Sum P (Sum (Sum Q R) G)

include hν hr in
theorem eventually_cirFourTermAdjoint {P Q R G : Pred} {x : D} {κ k : ℝ}
    (hκ : 0 < κ) (hk : 0 ≤ k) (h : ∀ᶠ y in 𝓝 x, Ref P y κ k)
    (u : Small Q x) (v : Small R x) (w : Small G x)
    (hp : OneForm P) (hq : OneForm Q) (hr₀ : OneForm R) (hg : OneForm G) :
    ∀ᶠ y in 𝓝 x, HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) j
      (IsCIRFourTermForm (ν := ν) (rate := rate) j P Q R G) y := by
  have ha := HasCIRSmallBandCorrection.add j (HasCIRSmallBandCorrection.add j u v) w
  have he := IsCIRSingleTimeForm.add j (IsCIRSingleTimeForm.add j hq hr₀) hg
  exact HasCIRSmallBandCorrection.adjoint hν hr j hκ hk h ha hp he

end DufetelleMath.MathematicalFinance
