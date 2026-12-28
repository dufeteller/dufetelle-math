/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandGeneratorData
import DufetelleMath.MathematicalFinance.CIRMovingRatioShift
import DufetelleMath.MathematicalFinance.CIRSignedPivotIntegral

/-! The physical mass on a light transition between two arbitrary dates. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "U[" t "]" => (Lp V 2 τ[t] : Type)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "P[" t "]" => C(Icc (0 : ℝ) t,H)
local notation "Path" => (ℝ → ℝ → ℝ)

variable {a : ℝ} {q c r w d p f g Q : ℝ → ℝ → ℝ}
local notation "Op" => (H →L[ℝ] H)
local notation "Step" => IsCIRBandStep hν hr ξ 0 a q c r w d p
local notation "price[" i "]" => fun x => a*(1+w i x)
local notation "cross[" i "]" => fun x => c i x*(1+p i x)

/-- The probability and the ratio used at each endpoint of an interval. -/
def IsCIRBandReference (ν rate T : ℝ) (Q f : Path) : Prop :=
  ∀ t ∈ Icc 0 T, IsCIRProbabilityReference ν rate (Q t) ∧
    ∀ x, f t x = Q t x / cirPriceBandWeight 0 x

/-- On each closed subinterval the frozen propagator preserves the
signed integral with respect to the moving product reference. -/
theorem IsCIRBandStep.mass {Z : Op} (h : Step s t Z)
    (hs : 0 ≤ s) (ht : t ≤ T) (hh : IsCIRBandProfile T q c r w d p f g)
    (hp : IsCIRBandReference ν rate T Q f) (v : H) :
    (∫ z, Z v z ∂cirPriceGammaLaw ν rate (Q t)) =
      ∫ z, v z ∂cirPriceGammaLaw ν rate (Q s) := by
  refine h.elim fun hst hl => hl.elim fun L hA => hA.elim fun A ha =>
    ha.1.elim fun R hX => hX.elim fun X hx => ?_
  have hD : 0 ≤ t-s := sub_nonneg.mpr hst
  have he := IsCIRBandProfile.equation hν hr ξ hh hs ht ha.2.1 ha.2.2 (X v)
  have hc := cirPivotAction_massBalance hν hr hD ξ (fun u => price[(s+u)])
    (fun u => cross[(s+u)]) (fun u => f (s+u)) (fun u => g (s+u))
    (hh.1.shift hs ht) hx.1 v he
  let e := hc.choose
  have hv := hc.choose_spec.1
  let τ₁ : Icc (0 : ℝ) (t-s) := ⟨t-s,hD,le_rfl⟩
  have hz : Z v = R v τ₁ := congrArg (fun M : Op => M v) hx.2
  have h₀ : ∀ᵐ z ∂μ, e 0 z = f s z.1 := by
    simpa only [add_zero] using hv 0 ⟨le_rfl,hD⟩
  have h₁ : ∀ᵐ z ∂μ, e (t-s) z = f t z.1 := by
    simpa only [add_sub_cancel] using hv (t-s) τ₁.prop
  have ps := hp s ⟨hs,hst.trans ht⟩
  have pt := hp t ⟨hs.trans hst,ht⟩
  have hpair : ⟪Z v,e (t-s)⟫_ℝ = ⟪v,e 0⟫_ℝ :=
    (congrArg (fun b : H => ⟪b,e (t-s)⟫_ℝ) hz).trans (hc.choose_spec.2 τ₁)
  exact (inner_cirPriceGammaLaw_mass hν hr 0 pt.1 pt.2 (Z v) _ h₁).symm.trans
    (hpair.trans (inner_cirPriceGammaLaw_mass hν hr 0 ps.1 ps.2 v _ h₀))

end DufetelleMath.MathematicalFinance
