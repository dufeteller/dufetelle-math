/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStepMass

/-! Recovery of the frozen light action from the physical generator data. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff Topology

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

/-- With a strictly positive reference, the spatial and temporal logarithmic
derivatives determine the score and reaction in the band form. -/
theorem IsCIRGeneratorEquationAt.bandAction {a : ℝ} {q c r w d p f g : ℝ → ℝ} {A : Y}
    {u : V} {du : V →L[ℝ] ℝ}
    (h : IsCIRGeneratorEquationAt hν hr ξ (fun x => a*(1+w x)) (fun x => c x*(1+p x))
      f g u du)
    (ht : IsCIRBandTimeForm hν hr ξ 0 a q c r w d p A)
    (hw : ContDiff ℝ 1 w) (hd : ∀ x, deriv w x = d x) (hpos : ∀ x, 0 < f x)
    (hf : ∀ x, deriv f x = -(cirPriceBandScore 0 x - q x) * f x)
    (hg : ∀ x, g x = r x * f x) : du + A u = 0 := by
  obtain ⟨_,_,q',a',b',c',L,R,hz,hr',he⟩ := h
  refine (congrArg (fun B : Y => du + B u)
    (IsCIRBandTimeForm.unique hν hr ξ 0 ht ?_)).trans he
  refine ⟨(a',b',c'),L,R,rfl,?_⟩
  refine (hz.and hr').mono fun z h₀ => ?_
  obtain ⟨⟨ha,hb,hc,hl,hf'⟩,hg'⟩ := h₀
  have hL : L z = cirPriceBandScore 0 z.1 - q z.1 :=
    neg_injective (mul_right_cancel₀ (hpos _).ne' (hf'.symm.trans (hf _)))
  have hq : q' z.1 = q z.1 := sub_right_injective (hl.symm.trans hL)
  have hR : R z = r z.1 := mul_right_cancel₀ (hpos _).ne' (hg'.symm.trans (hg _))
  have hdw : deriv (fun x => a*(1+w x)) z.1 = a * d z.1 :=
    ((((hw.differentiable one_ne_zero z.1).hasDerivAt).const_add 1).const_mul a).deriv.trans
      (congrArg (a * ·) (hd z.1))
  refine ⟨ha,hb.trans ?_,hc,hL,hR⟩
  rw [hdw,hq]
  ring

/-- Two physical ratios of the same reference have the same derivative
at every interior date, irrespective of how they are extended beyond the horizon. -/
theorem IsCIRMovingRatio.eq_derivative {Q f g f' g' : Path}
    (h : IsCIRMovingRatio T f g) (h' : IsCIRMovingRatio T f' g')
    (hf : ∀ t ∈ Icc 0 T, ∀ x, f t x = Q t x / cirPriceBandWeight 0 x)
    (hf' : ∀ t ∈ Icc 0 T, ∀ x, f' t x = Q t x / cirPriceBandWeight 0 x)
    (ht : t ∈ Ioo 0 T) : g t = g' t := by
  funext x
  have he : (fun s => f' s x) =ᶠ[𝓝 t] (fun s => f s x) :=
    (show ∀ᶠ u in 𝓝 t, u ∈ Ioo 0 T from isOpen_Ioo.mem_nhds ht).mono fun u hu =>
      (hf' u (Ioo_subset_Icc_self hu) x).trans (hf u (Ioo_subset_Icc_self hu) x).symm
  exact ((h.2.2.2.1 t ht x).congr_of_eventuallyEq he).unique (h'.2.2.2.1 t ht x)

end DufetelleMath.MathematicalFinance
