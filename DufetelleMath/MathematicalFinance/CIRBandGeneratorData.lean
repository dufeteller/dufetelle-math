/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStep
import DufetelleMath.MathematicalFinance.CIRPivotMassBalance
import DufetelleMath.MathematicalFinance.CIRPivotGeneratorBalance

/-! Generator data of the frozen price and covariance on a light interval. -/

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

/-- The spatial regularity and the two logarithmic identities needed
for the physical generator. No solution is part of these data. -/
def IsCIRBandProfile (T : ℝ) (q c r w d p f g : Path) : Prop :=
  IsCIRMovingRatio T f g ∧ ∀ u ∈ Ioo 0 T,
    ContDiff ℝ 1 (w u) ∧ (∀ x, deriv (w u) x = d u x) ∧
    Continuous (c u) ∧ Continuous (p u) ∧
    (∀ x, deriv (f u) x = -(cirPriceBandScore 0 x - q u x) * f u x) ∧
    (∀ x, g u x = r u x * f u x)

theorem IsCIRBandTimeForm.generator {a : ℝ} {q c r w d p f g : ℝ → ℝ} {A : Y}
    (h : IsCIRBandTimeForm hν hr ξ 0 a q c r w d p A)
    (hw : ContDiff ℝ 1 w) (hd : ∀ x, deriv w x = d x)
    (hc : Continuous c) (hp : Continuous p)
    (hf : ∀ x, deriv f x = -(cirPriceBandScore 0 x - q x) * f x)
    (hg : ∀ x, g x = r x * f x) {u : V} {du : V →L[ℝ] ℝ} (he : du + A u = 0) :
    IsCIRGeneratorEquationAt hν hr ξ (fun x => a*(1+w x)) (fun x => c x*(1+p x)) f g u du := by
  refine h.elim fun v hv => hv.elim fun L hL => hL.elim fun R hR => ?_
  refine ⟨contDiff_const.mul (contDiff_const.add hw),hc.mul (continuous_const.add hp),
    q,v.1,v.2.1,v.2.2,L,R,?_,?_,?_⟩
  · refine hR.2.mono fun z hz => ⟨hz.1,?_,hz.2.2.1,hz.2.2.2.1,?_⟩
    · have hder : deriv (fun x => a*(1+w x)) z.1 = a * d z.1 := by
        have h₀ := (hw.differentiable one_ne_zero z.1).hasDerivAt
        exact ((h₀.const_add 1).const_mul a).deriv.trans (congrArg (a * ·) (hd z.1))
      rw [hz.2.1,hder]
      ring
    · rw [hf,hz.2.2.2.1]
  · exact hR.2.mono fun z hz => (hg z.1).trans (congrArg (· * f z.1) hz.2.2.2.2.symm)
  · exact (congrArg (fun M : Y => du + M u) hR.1.symm).trans he

variable {a : ℝ} {q c r w d p f g : ℝ → ℝ → ℝ}

local notation "Form[" i "," A "]" => IsCIRBandTimeForm hν hr ξ 0 a
  (q i) (c i) (r i) (w i) (d i) (p i) A
local notation "price[" i "]" => fun x => a*(1+w i x)
local notation "cross[" i "]" => fun x => c i x*(1+p i x)

theorem IsCIRBandProfile.equation (h : IsCIRBandProfile T q c r w d p f g)
    (hs : 0 ≤ s) (ht : t ≤ T) {L : B[t-s]} {A : ℝ → Y}
    (ha : RepresentsPivotAction L A) (hf : ∀ x, Form[(s+x),(A x)]) (u : U[t-s]) :
    ∀ᵐ x ∂τ[t-s], IsCIRGeneratorEquationAt hν hr ξ (price[(s+x)]) (cross[(s+x)])
      (f (s+x)) (g (s+x)) (u x) ((-(L u)) x) := by
  have hm : ∀ᵐ x ∂τ[t-s], x ∈ Ioo 0 (t-s) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ((hm.and (ha u)).and (Lp.coeFn_neg (L u))).mono fun x hx => ?_
  have hi : s+x ∈ Ioo 0 T := ⟨add_pos_of_nonneg_of_pos hs hx.1.1.1,
    (add_lt_add_right hx.1.1.2 s).trans_le ((add_sub_cancel s t).le.trans ht)⟩
  have hd := h.2 _ hi
  refine IsCIRBandTimeForm.generator hν hr ξ (hf x) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2 ?_
  exact (congrArg (fun z : V →L[ℝ] ℝ => z + A x (u x)) hx.2).trans
    ((congrArg (fun z : V →L[ℝ] ℝ => -z + A x (u x)) hx.1.2).trans (neg_add_cancel _))

end DufetelleMath.MathematicalFinance
