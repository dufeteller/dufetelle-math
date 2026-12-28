/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerFactorComponent
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms

/-! The three terms of the perturbed vertical current on physical paths. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

attribute [local instance] cirVariableMomentGraphGroup cirVariableMomentGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirPriceValueTest ν₀ hr j heavy
local notation "D" => cirPriceWeakDerivativeTest ν₀ hr j heavy
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "Q[" i "]" => cirClosedEnergyGraph_hardyMul hν hr j heavy i

/-- Only pointwise time continuity is used for the normalized vertical current. -/
structure IsCIRFactorCoefficient (b : Icc (0 : ℝ) T → ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ∀ t, ContDiffOn ℝ ∞ (b t) (Ioi 0)
  nonneg : 0 ≤ C
  bound : ∀ t y, 0 < y → ‖b t y‖ ≤ C
  time : ∀ y, 0 < y → Continuous (fun t => b t y)

/-- No price center, time or order enters this operator bound. -/
noncomputable def cirVerticalCurrentBudget (ν rate A B C : ℝ) :=
  A + B*cirHardyMultiplierBudget ν rate true + C*cirHardyMultiplierBudget ν rate false

local notation "E" => (Lp V 2 τ : Type)
local notation "P" => (Lp H 2 τ : Type)
local notation "K[" x "," y "," z "]" => cirVerticalCurrentBudget ν rate x y z

private theorem current_norm {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (F G L : E →L[ℝ] P) (hF : ‖F‖ ≤ A*‖Y‖) (hG : ‖G‖ ≤ B*‖Q[true]‖)
    (hL : ‖L‖ ≤ C*‖Q[false]‖) : ‖F+G+L‖ ≤ K[A,B,C] := by
  have hf : ‖F‖ ≤ A := hF.trans ((mul_le_mul_of_nonneg_left
    (norm_cirClosedEnergyGraph_component_op_le 2) ha).trans_eq (mul_one A))
  have hg := hG.trans (mul_le_mul_of_nonneg_left
    (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy true) hb)
  have hl := hL.trans (mul_le_mul_of_nonneg_left
    (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false) hc)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hf hg)) hl)

/-- A bounded physical path operator at either weight for coefficients of
√y ∂y u, u/√y and √y u. The same operator acts on each weak price derivative. -/
theorem exists_cirBochnerVerticalCurrent (hT : 0 ≤ T) {a b c : Θ → ℝ → ℝ} {A B C : ℝ}
    (ha : IsCIRFactorCoefficient a A) (hb : IsCIRFactorCoefficient b B)
    (hc : IsCIRFactorCoefficient c C) :
    ∃ F : E →L[ℝ] P, ‖F‖ ≤ K[A,B,C] ∧
      (∀ u, ∀ᵐ t ∂τ, F u t =ᵐ[μ] fun z =>
        let s := projIcc 0 T hT t
        a s z.2 * Y (u t) z + b s z.2 * ((Real.sqrt z.2)⁻¹ * S (u t) z) +
          c s z.2 * (Real.sqrt z.2 * S (u t) z)) ∧
      ∀ u v, (∀ φ : cirInteriorTests, (X φ).compLpL 2 τ v = (D φ).compLpL 2 τ u) →
        ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative j heavy (F u t) (F v t) := by
  have h₁ := exists_cirBochnerFactorComponent hν hr j heavy hT Y
    (cirVerticalGradient_hasWeakPriceDerivative hν hr j heavy)
    a ha.smooth ha.nonneg ha.bound ha.time
  have h₂ := exists_cirBochnerFactorComponent hν hr j heavy hT Q[true]
    (cirHardy_hasWeakPriceDerivative hν hr j heavy true)
    b hb.smooth hb.nonneg hb.bound hb.time
  have h₃ := exists_cirBochnerFactorComponent hν hr j heavy hT Q[false]
    (cirHardy_hasWeakPriceDerivative hν hr j heavy false)
    c hc.smooth hc.nonneg hc.bound hc.time
  refine h₁.elim fun F hF => h₂.elim fun G hG => h₃.elim fun L hL => ?_
  have hs (u : E) : ∀ᵐ t ∂τ, (F+G+L) u t = F u t + G u t + L u t := by
    filter_upwards [Lp.coeFn_add (F u+G u) (L u),Lp.coeFn_add (F u) (G u)] with t h₄ h₅
    exact h₄.trans (congrArg (· + L u t) h₅)
  refine ⟨F+G+L,current_norm hν hr j heavy ha.nonneg hb.nonneg hc.nonneg F G L hF.1 hG.1 hL.1,?_,?_⟩
  · intro u
    filter_upwards [hs u,hF.2.1 u,hG.2.1 u,hL.2.1 u] with t ht hf hg hl
    refine (congrArg (fun w : H => ⇑w) ht).eventuallyEq.trans ?_
    filter_upwards [Lp.coeFn_add (F u t + G u t) (L u t), Lp.coeFn_add (F u t) (G u t),
      hf,hg,hl,cirClosedEnergyGraph_hardyMul_ae hν hr j heavy true (u t),
      cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false (u t)] with z hz h' hf' hg' hl' hq hr'
    let r := projIcc 0 T hT t
    have hg₀ := hg'.trans (congrArg (b r z.2 * ·) hq)
    have hl₀ := hl'.trans (congrArg (c r z.2 * ·) hr')
    exact hz.trans (congrArg₂ (· + ·) (h'.trans (congrArg₂ (· + ·) hf' hg₀)) hl₀)
  · intro u v huv
    filter_upwards [hs u,hs v,hF.2.2 u v huv,hG.2.2 u v huv,hL.2.2 u v huv] with t hu hv hf hg hl
    exact (congrArg₂ (cirFluxHasWeakPriceDerivative j heavy) hu hv).mpr
      (cirFluxHasWeakPriceDerivative_add hν hr j heavy
        (cirFluxHasWeakPriceDerivative_add hν hr j heavy hf hg) hl)

end DufetelleMath.MathematicalFinance
