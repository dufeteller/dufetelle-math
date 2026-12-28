/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorBalance
import DufetelleMath.MathematicalFinance.CIRMassEquation
import Foundations.Analysis.PivotActionBalance

/-! Conservation of mass for propagated signed pivot data. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Lp V 2 τ : Type)
local notation "B" => (U →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ : Type))
local notation "P" => C(Θ,H)

local notation "F" => (Lp ℝ ⊤ μ : Type)

/-- The corrected spatial gradient of the mass test vanishes. The
remaining reaction accounts for the time derivative of the reference. -/
theorem IsCIRGeneratorEquationAt.mass {ξ : ℝ} {A C f d : ℝ → ℝ} {u : V}
    {du : V →L[ℝ] ℝ} (h : IsCIRGeneratorEquationAt hν hr ξ A C f d u du)
    (w : V) (hw : ∀ᵐ z ∂μ, S[0] w z = f z.1)
    (hx : ∀ᵐ z ∂μ, S[1] w z = deriv f z.1 * Real.sqrt (rate*z.2/ν)) (hy : S[2] w = 0) :
    ∃ v : H, (∀ᵐ z ∂μ, v z = d z.1) ∧ ⟪S[0] u, v⟫_ℝ = - du w := by
  obtain ⟨_,_,q,a,b,c,L,r,hp,hd,he⟩ := h
  let v := boundedRealLpMultiplier (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r) (S[0] w)
  have hv : ∀ᵐ z ∂μ, v z = r z * S[0] w z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r) (S[0] w)
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv,hw,hd] with z h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  have hi : cirLocalSpatialForm hν hr ξ 0 false a b c L 0 r u w = ⟪S[0] u,v⟫_ℝ := by
    refine (cirLocalSpatialForm_integral hν hr ξ 0 false a b c L 0 r u w).trans ?_
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
    · apply integral_eq_zero_of_ae
      have hy' : S[2] w =ᵐ[μ] (0 : Z → ℝ) := hy ▸ Lp.coeFn_zero ℝ 2 μ
      filter_upwards [hp,hw,hx,hy',Lp.coeFn_zero ℝ ⊤ μ] with z h₁ h₂ h₃ h₄ h₅
      rw [h₃,h₁.2.2.2.2,h₂,h₄,h₅,Pi.zero_apply]
      ring
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with z hz
      rw [Real.inner_apply,hz]
      ring
  exact hi.symm.trans (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (DFunLike.congr_fun he w)))

/-- Unmarked intervals preserve the initial mass of any signed state. -/
theorem cirPivotAction_massBalance (ξ : ℝ) (A C f d : ℝ → ℝ → ℝ)
    (hf : IsCIRMovingRatio T f d) {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h : IsPivotActionPropagation hT S[0] L R X) (p : H)
    (he : ∀ᵐ t ∂τ, IsCIRGeneratorEquationAt hν hr ξ (A t) (C t) (f t) (d t)
      (X p t) ((-(L (X p))) t)) :
    ∃ v : ℝ → H, (∀ s ∈ Θ, ∀ᵐ z ∂μ, v s z = f s z.1) ∧ ∀ t : Θ,
      ⟪R p t,v t.val⟫_ℝ = ⟪p,v 0⟫_ℝ := by
  have hbound := hf.2.2.2.2.choose_spec.choose_spec
  have hc := hf.2.1
  have hd := hf.2.2.2.1
  have hh₀ := exists_cirMassTestCurve hν hr hT f hf.1 hbound.1 hc hf.2.2.1
  let w := hh₀.choose
  have hw := hh₀.choose_spec.1
  have hw' := hh₀.choose_spec.2
  let v := fun s => S[0] (w s)
  have hv : ∀ s ∈ Θ, ∀ᵐ z ∂μ, v s z = f s z.1 := fun s h => (hw' s h).1
  have hK := (exists_cirMassProfile_lipschitz hν hr f d v hv hc hd hbound.2).choose_spec.2
  have hD : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S[0] (X p t),v s⟫_ℝ)
      (0 - (-(L (X p))) t (w t)) t := by
    have hmem : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    refine (hmem.and he).mono fun s hs => ?_
    have hh := hw' s (Ioo_subset_Icc_self hs.1)
    have hm := IsCIRGeneratorEquationAt.mass hν hr hs.2 (w s) hh.1 hh.2.1 hh.2.2
    rw [zero_sub]
    exact (hasDerivAt_cirMassProfile_inner hν hr f d v hv hd hbound.2 s hs.1 hm.choose hm.choose_spec.1
      (S[0] (X p s))).congr_deriv hm.choose_spec.2
  have hb := h.balance p w (fun _ => 0) hw hK hD
  refine ⟨v,hv,fun t => sub_eq_zero.mp ?_⟩
  exact (hb.2 t).trans (integral_zero _ _)

end DufetelleMath.MathematicalFinance
