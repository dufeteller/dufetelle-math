/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPivotBalance
import DufetelleMath.MathematicalFinance.CIRBandStepMass
import DufetelleMath.MathematicalFinance.CIRFormStep

/-! Local generator data and conservation of signed mass between arbitrary dates. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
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

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {n : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T n : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "I" => (Θ × ℝ)
local notation "Op" => (H →L[ℝ] H)
local notation "cl[" t "]" => clampTimeInterval hT.le t
local notation "Pred" => (ℝ → Y → Prop)

/-- Identification at a single date for arbitrary spatial arguments. The
condition on the form does not involve any evolution or initial data. -/
def IsCIRPerturbedFormProfile (a ξ : ℝ) (c : Path) (w p : I → ℝ)
    (e : Param) (f g : Path) (F : Pred) : Prop :=
  IsCIRMovingRatio T f g ∧ ∀ t ∈ Ioo 0 T, ∀ (A : Y), F t A →
    ∀ (u : V) (du : V →L[ℝ] ℝ), du + A u = 0 →
    IsCIRPerturbedEquationAt hν hr hT a ξ c w p e cl[t] (f t) (g t) u du

variable {a ξ : ℝ} {c f g Q : ℝ → ℝ → ℝ} {w p : Icc (0 : ℝ) T × ℝ → ℝ}
  {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
  {F : ℝ → ((cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false) : Type) →L[ℝ]
    (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false) : Type) →L[ℝ] ℝ) → Prop}
local notation "Profile" => IsCIRPerturbedFormProfile hν hr hT a ξ c w p e f g F
local notation "Step" => IsCIRFormStep ν rate 0 F

theorem IsCIRPerturbedFormProfile.equation (h : Profile)
    (hs : 0 ≤ s) (ht : t ≤ T) {L : B[t-s]} {A : ℝ → Y}
    (ha : RepresentsPivotAction L A) (hf : ∀ x, F (s+x) (A x)) (u : U[t-s]) :
    ∀ᵐ x ∂τ[t-s], IsCIRPerturbedEquationAt hν hr hT a ξ c w p e cl[(s+x)]
      (f (s+x)) (g (s+x)) (u x) ((-(L u)) x) := by
  have hm : ∀ᵐ x ∂τ[t-s], x ∈ Ioo 0 (t-s) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ((hm.and (ha u)).and (Lp.coeFn_neg (L u))).mono fun x hx => ?_
  have hi : s+x ∈ Ioo 0 T := ⟨add_pos_of_nonneg_of_pos hs hx.1.1.1,
    (add_lt_add_right hx.1.1.2 s).trans_le ((add_sub_cancel s t).le.trans ht)⟩
  refine h.2 _ hi (A x) (hf x) (u x) ((-(L u)) x) ?_
  exact (congrArg (fun z : V →L[ℝ] ℝ => z + A x (u x)) hx.2).trans
    ((congrArg (fun z : V →L[ℝ] ℝ => -z + A x (u x)) hx.1.2).trans (neg_add_cancel _))

/-- On each closed subinterval the perturbed propagator preserves the
signed integral with respect to the moving product reference. -/
theorem IsCIRFormStep.perturbedMass {Z : Op} (h : Step s t Z)
    (hs : 0 ≤ s) (ht : t ≤ T) (hh : Profile)
    (hp : IsCIRBandReference ν rate T Q f) (v : H) :
    (∫ z, Z v z ∂cirPriceGammaLaw ν rate (Q t)) =
      ∫ z, v z ∂cirPriceGammaLaw ν rate (Q s) := by
  refine h.elim fun hst hl => hl.elim fun L hA => hA.elim fun A ha =>
    ha.1.elim fun R hX => hX.elim fun X hx => ?_
  have hD : 0 ≤ t-s := sub_nonneg.mpr hst
  have he := IsCIRPerturbedFormProfile.equation hν hr hT hh hs ht ha.2.1 ha.2.2 (X v)
  have hc := cirPerturbedPivotAction_massBalance hν hr hD hT a ξ c
    (fun u => f (s+u)) (fun u => g (s+u)) w p e (fun u => cl[(s+u)])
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
