/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandPriceAdjoint
import Foundations.Analysis.PivotTerminalComposition

/-! The physical fields uniquely determine the form at each date. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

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

/-- The five actual coefficients in the light form at one observation time. -/
def IsCIRBandTimeForm (a : ℝ) (q c r w d p : ℝ → ℝ) (A : Y) : Prop :=
  ∃ (u : W) (L R : F), A = Loc u.1 u.2.1 u.2.2 L 0 R ∧
    ∀ᵐ z ∂μe, u.1 z = a*(1+w z.1) ∧
      u.2.1 z = a/2*(1+q z.1)*(1+w z.1)+a/2*d z.1 ∧
      u.2.2 z = c z.1*(1+p z.1) ∧
      L z = cirPriceBandScore j z.1 - q z.1 ∧ R z = r z.1

theorem IsCIRBandTimeForm.unique {a : ℝ} {q c r w d p : ℝ → ℝ} {A A' : Y}
    (h : IsCIRBandTimeForm hν hr ξ j a q c r w d p A)
    (h' : IsCIRBandTimeForm hν hr ξ j a q c r w d p A') : A = A' := by
  refine h.elim fun u hu => hu.elim fun L hL => hL.elim fun R hR =>
    h'.elim fun v hv => hv.elim fun M hM => hM.elim fun N hN => ?_
  have he := hR.2.and hN.2
  have huv : u = v := Prod.ext
    (Lp.ext (he.mono fun _ hz => hz.1.1.trans hz.2.1.symm))
    (Prod.ext (Lp.ext (he.mono fun _ hz => hz.1.2.1.trans hz.2.2.1.symm))
      (Lp.ext (he.mono fun _ hz => hz.1.2.2.1.trans hz.2.2.2.1.symm)))
  have hlm : L = M := Lp.ext (he.mono fun _ hz => hz.1.2.2.2.1.trans hz.2.2.2.2.1.symm)
  have hrn : R = N := Lp.ext (he.mono fun _ hz => hz.1.2.2.2.2.trans hz.2.2.2.2.2.symm)
  exact hR.1.trans ((congrArg (fun x : W => Loc x.1 x.2.1 x.2.2 L 0 R) huv).trans
    ((congrArg₂ (fun l n => Loc v.1 v.2.1 v.2.2 l 0 n) hlm hrn).trans hN.1.symm))

/-- The time-dependent form can be read at every selected date,
even when the two time parametrizations have different lengths. -/
theorem RepresentsCIRBandMarketAction.timeForm {T a : ℝ} {q c r : Θ → ℝ → ℝ}
    {θ : ℝ → Θ} (w d p : ℝ → ℝ → ℝ) {X : B[T]}
    (h : RepresentsCIRBandMarketAction hν hr ξ j a q c r θ
      (fun v => w v.1 v.2.1) (fun v => d v.1 v.2.1) (fun v => p v.1 v.2.1) X) :
    ∃ A : ℝ → Y, RepresentsPivotAction X A ∧ ∀ t,
      IsCIRBandTimeForm hν hr ξ j a (q (θ t)) (c (θ t)) (r (θ t)) (w t) (d t) (p t) (A t) := by
  refine h.elim fun u hu => hu.elim fun L hL => hL.elim fun R hR =>
    ⟨_,hR.1,fun t => ⟨u t,L t,R t,rfl,hR.2 t⟩⟩

end DufetelleMath.MathematicalFinance
