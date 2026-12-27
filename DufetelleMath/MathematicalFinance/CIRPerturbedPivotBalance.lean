/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedEquationMass
import DufetelleMath.MathematicalFinance.CIRPivotGeneratorBalance

/-! Perturbed mass and generator identities on an arbitrary translated interval. -/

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

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T₀ : ℝ} {n : ℕ} (ht₀ : 0 < T₀)
local notation "Θ₀" => Icc (0 : ℝ) T₀
local notation "Dir" => (cirJointVarianceDirections T₀ n : Type)
local notation "Param" => (cirFactorDirections T₀ × Dir × Dir)
local notation "I" => (Θ₀ × ℝ)

/-- Unmarked intervals preserve the initial mass of any signed state. -/
theorem cirPerturbedPivotAction_massBalance (a ξ : ℝ) (c f d : ℝ → ℝ → ℝ)
    (w₀ p₀ : I → ℝ) (e₀ : Param) (θ : ℝ → Θ₀)
    (hf : IsCIRMovingRatio T f d) {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h : IsPivotActionPropagation hT S[0] L R X) (p : H)
    (he : ∀ᵐ t ∂τ, IsCIRPerturbedEquationAt hν hr ht₀ a ξ c w₀ p₀ e₀ (θ t) (f t) (d t)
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
    have hm := IsCIRPerturbedEquationAt.mass hν hr ht₀ hs.2 (w s) hh.1 hh.2.1 hh.2.2
    rw [zero_sub]
    exact (hasDerivAt_cirMassProfile_inner hν hr f d v hv hd hbound.2 s hs.1 hm.choose hm.choose_spec.1
      (S[0] (X p s))).congr_deriv hm.choose_spec.2
  have hb := h.balance p w (fun _ => 0) hw hK hD
  refine ⟨v,hv,fun t => sub_eq_zero.mp ?_⟩
  exact (hb.2 t).trans (integral_zero _ _)

/-- The weak joint generator identity for arbitrary signed initial data
in the light pivot. Both endpoints are included. -/
theorem cirPerturbedPivotAction_generatorBalance (a ξ : ℝ) (c f d : ℝ → ℝ → ℝ)
    (w₀ p₀ : I → ℝ) (e₀ : Param) (θ : ℝ → Θ₀)
    (hf : IsCIRMovingRatio T f d) {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h : IsPivotActionPropagation hT S[0] L R X) (p : H)
    (he : ∀ᵐ t ∂τ, IsCIRPerturbedEquationAt hν hr ht₀ a ξ c w₀ p₀ e₀ (θ t) (f t) (d t)
      (X p t) ((-(L (X p))) t)) (φ : Z → ℝ) (hφ : IsCIRGeneratorTest φ) :
    let b := fun t => cirPerturbedGeneratorIntegral a ξ c w₀ p₀ e₀ (θ t) (f t) (X p t) φ
    IntegrableOn b (Ioc 0 T) ∧ ∃ v : ℝ → H,
      (∀ s ∈ Θ, ∀ᵐ z ∂μ, v s z = f s z.1 * φ z) ∧ ∀ t : Θ,
        ⟪R p t,v t.val⟫_ℝ - ⟪p,v 0⟫_ℝ = ∫ s in Ioc 0 t.val, b s := by
  intro b
  have hs := hf.1
  have hc := hf.2.1
  have hx := hf.2.2.1
  have hd := hf.2.2.2.1
  have hbound := hf.2.2.2.2.choose_spec.choose_spec
  have hB := hbound.1
  have hN := hbound.2
  have e := exists_cirJointGeneratorTestCurve hν hr hT f hs hB hc hx φ hφ
  let w := e.choose
  let v := e.choose_spec.choose
  have hv := e.choose_spec.choose_spec.2.1
  have hobs := e.choose_spec.choose_spec.2.2
  let W := fun t => S[0] (w t)
  let Y := fun t => S[0] (v t)
  have hW (s : ℝ) (hs : s ∈ Θ) : ∀ᵐ z ∂μ, W s z = f s z.1 := (hobs s hs).1
  have hY (s : ℝ) (hs : s ∈ Θ) : ∀ᵐ z ∂μ, Y s z = f s z.1 * φ z :=
    (hobs s hs).2.mono fun _ h => h.1
  have hp : MemLp φ ⊤ μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hK := (exists_cirJointGeneratorProfile_lipschitz hν hr f d W hW hc hd hN φ hp Y hY).choose_spec.2
  have hD : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S[0] (X p t), Y s⟫_ℝ)
      (b t - (-(L (X p))) t (v t)) t := by
    have hmem : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    refine (hmem.and he).mono fun t ht => ?_
    have hi := Ioo_subset_Icc_self ht.1
    have hl := IsCIRPerturbedEquationAt.pair hν hr ht₀ (w t) (v t) hφ (hs t hi)
      (hW t hi) (hobs t hi).2 ht.2
    let D := hl.choose
    let R := hl.choose_spec.choose
    have hR := hl.choose_spec.choose_spec
    have hpair := hasDerivAt_cirJointGeneratorProfile_inner hν hr f d W hW hd hN φ hp
      Y hY t ht.1 D hR.1 R hR.2.1 (S[0] (X p t))
    exact hpair.congr_deriv hR.2.2
  have h := h.balance p v b hv hK hD
  exact ⟨h.1,Y,hY,h.2⟩

end DufetelleMath.MathematicalFinance
