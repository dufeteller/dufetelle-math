/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandAction

/-! The reference action with its relative scalar fields on all subintervals. -/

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

theorem hasCIRBandAction_of_scalar
    {a Q C N κ β ε : ℝ} {q c r : Θ → ℝ → ℝ}
    (h : HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ j a Q C κ ε)
    {ι : I → Θ} (hι : Measurable ι) (f d : E → I × ℝ → ℝ)
    (hf : ∀ θ : ℝ → I, Measurable θ → HasCIRScalarFrozenData μe f d K θ)
    (g : D → E × E) {x : D} (hg : AnalyticAt ℝ g x)
    (he : ‖g x‖ ≤ cirIncrementJetTolerance ε) :
    HasCIRBandAction (ν := ν) (rate := rate) j
      (fun y i => IsCIRBandTimeForm hν hr ξ j a (q (ι i)) (c (ι i)) (r (ι i))
        (fun z => f (g y).1 (i,z)) (fun z => d (g y).1 (i,z)) (fun z => f (g y).2 (i,z)))
      x (κ/2) (2*β) := by
  intro T θ hθ
  have hk : K*‖g x‖ ≤ ε := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K)).trans_eq
    (mul_div_cancel₀ ε (by positivity : K ≠ 0))
  refine (h T _ (hι.comp hθ)).elim fun b hb => hb.elim fun L hL => hL.elim fun R hR => ?_
  have hd := hf θ hθ
  have ha := exists_cirFrozenJetAction hν hr ξ j false hR.1 hd
  refine ha.elim fun A hA => ⟨A ∘ g,((hA.2.2 (g x)).comp hg),?_,?_⟩
  · exact RepresentsCIRFrozenAction.local_of_small hν hr ξ j false
      hR.1 hd (hA.1 (g x)) hk hs
  intro y
  refine (hA.1 (g y)).elim fun u hu => ⟨_,hu.1,fun t => ⟨u t,L t,R t,rfl,?_⟩⟩
  refine ((hR.2 t).and (hu.2 t)).mono fun z hz => ?_
  have h₀ := hz.1
  have h₁ := hz.2
  refine ⟨?_,?_,?_,h₀.2.2.2⟩
  · rw [h₁.1,h₀.1]
  · rw [h₁.2.1,h₀.2.1,h₀.1]
    rfl
  · rw [h₁.2.2,h₀.2.2.1]
    rfl

end DufetelleMath.MathematicalFinance
