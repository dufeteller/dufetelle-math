/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorEquation
import DufetelleMath.MathematicalFinance.CIRGeneratorBalance

/-! Initial-interval primitive for the perturbed physical generator. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} {s : ℕ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "Z" => (ℝ × ℝ)
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "I" => (Θ × ℝ)
local notation "W[" w "," t "]" => (fun x : ℝ => 1+(w) ((t),x))
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr 0 false l 0
local notation "cl[" t "]" => clampTimeInterval hT.le t

/-- Time primitive of one compact generator test evaluated on the light trace. -/
def HasCIRPerturbedBalance (a ξ : ℝ) (c f : ℝ → ℝ → ℝ) (w p : I → ℝ) (e : Param)
    (U : V) (g : G) (φ : Z → ℝ) : Prop :=
    let b := fun t => cirPerturbedGeneratorIntegral a ξ c w p e cl[t] (f t) (U + g.val.1 t) φ
    IntegrableOn b (Ioc 0 T) ∧ ∃ v : ℝ → H,
      (∀ s ∈ Θ, ∀ᵐ z ∂μ, v s z = f s z.1 * φ z) ∧ ∀ t : Θ,
        ⟪S[0] U + Tr[g] t,v t.val⟫_ℝ - ⟪S[0] U,v 0⟫_ℝ = ∫ s in Ioc 0 t.val, b s

/-- The perturbed generator paired with the total graph has a time primitive
on every initial interval. Only the reference ratio is differentiated in time. -/
theorem cirPerturbedEquation_balance (a ξ : ℝ) (c f d : ℝ → ℝ → ℝ) (w p : I → ℝ) (e : Param)
    (hf : IsCIRMovingRatio T f d) (U : V) (g : G)
    (he : ∀ᵐ t ∂τ, IsCIRPerturbedEquationAt hν hr hT a ξ c w p e cl[t] (f t) (d t)
      (U + g.val.1 t) (g.val.2 t)) (φ : Z → ℝ) (hφ : IsCIRGeneratorTest φ) :
    HasCIRPerturbedBalance hT a ξ c f w p e U g φ := by
  unfold HasCIRPerturbedBalance
  intro b
  have hs := hf.1
  have hc := hf.2.1
  have hx := hf.2.2.1
  have hd := hf.2.2.2.1
  have hbound := hf.2.2.2.2.choose_spec.choose_spec
  have hB := hbound.1
  have hN := hbound.2
  have e := exists_cirJointGeneratorTestCurve hν hr hT.le f hs hB hc hx φ hφ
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
  have hD : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S[0] U + S[0] (g.val.1 t), Y s⟫_ℝ)
      (b t - g.val.2 t (v t)) t := by
    have hmem : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    refine (hmem.and he).mono fun t ht => ?_
    have hi := Ioo_subset_Icc_self ht.1
    have hl := IsCIRPerturbedEquationAt.pair hν hr hT (w t) (v t) hφ (hs t hi)
      (hW t hi) (hobs t hi).2 ht.2
    let D := hl.choose
    let R := hl.choose_spec.choose
    have hR := hl.choose_spec.choose_spec
    have hpair := hasDerivAt_cirJointGeneratorProfile_inner hν hr f d W hW hd hN φ hp
      Y hY t ht.1 D hR.1 R hR.2.1 (S[0] U + S[0] (g.val.1 t))
    have hrw : ⟪S[0] U + S[0] (g.val.1 t),R⟫_ℝ = b t - g.val.2 t (v t) :=
      (congrArg (fun e : H => ⟪e,R⟫_ℝ) (map_add S[0] U (g.val.1 t)).symm).trans hR.2.2
    exact hpair.congr_deriv hrw
  have h := zeroTracePivotTrace_balance hT S[0] (S[0] U) g v b hv hK hD
  exact ⟨h.1,Y,hY,h.2⟩

end DufetelleMath.MathematicalFinance
