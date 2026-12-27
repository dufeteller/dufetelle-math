/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalJet
import DufetelleMath.MathematicalFinance.CIRPhysicalPerturbedVerticalCurrent
import DufetelleMath.MathematicalFinance.CIRConstantStateNorm
import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import Foundations.Analysis.TimeContinuousImageGraph

/-! The vertical current at the equilibrium state, uniformly in the price centre. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirVariableMomentGraphGroup cirVariableMomentGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "A" => cirPriceValueTest (zero_lt_one.trans hν) hr j heavy
local notation "D" => cirPriceWeakDerivativeTest (zero_lt_one.trans hν) hr j heavy

private theorem verticalReference_weakTests (v : V) (hx : X v = 0)
    (u : Lp V 2 τ) (hu : ∀ᵐ t ∂τ, u t = v) (φ : cirInteriorTests) :
    (A φ).compLpL 2 τ (0 : Lp V 2 τ) = (D φ).compLpL 2 τ u := by
  have hd : D φ v = 0 := by
    change cirFluxNegativePriceTest hν hr j heavy φ (S v) = 0
    rw [cirFluxNegativePriceTest_apply,
      ← (cirClosedEnergyGraph_price_factor_weak_pairings (zero_lt_one.trans hν) hr j heavy φ v).1,hx]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with z hz
    rw [hz,Pi.zero_apply,zero_mul]
  rw [map_zero]
  symm
  apply Lp.ext
  filter_upwards [(D φ).coeFn_compLpL u,hu,Lp.coeFn_zero ℝ 2 τ] with t ht htv h₀
  exact ht.trans ((congrArg (D φ) htv).trans (hd.trans h₀.symm))

private theorem verticalReference_ae_zero {W G : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : W →L[ℝ] Lp G 2 τ) (p : G → G → Prop) (w : W)
    (h : ∀ᵐ t ∂τ, p (F w t) (F 0 t)) : ∀ᵐ t ∂τ, p (F w t) 0 := by
  filter_upwards [h,Lp.coeFn_zero G 2 τ] with t ht h₀
  have he : F 0 t = 0 := (congrArg (fun u : Lp G 2 τ => u t) F.map_zero).trans h₀
  exact (congrArg (p (F w t)) he).mp ht

include hν hr in
/-- The equilibrium contribution carries the same coefficient bound as the
linear current, times the reference mass and the square root of the horizon.
All its positive-order weak price derivatives vanish. -/
theorem exists_cirVerticalReferenceCurrent (hT : 0 ≤ T) (ξ : ℝ)
    {e b : Θ → ℝ → ℝ} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    let K := cirPerturbedVerticalFluxConstant ν rate * max ε (ξ^2*((2+ε)*ε))
    ∃ g : Lp H 2 τ,
      ‖g‖ ≤ K * (Real.sqrt T * Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ)) ∧
      (∀ᵐ t ∂τ, g t =ᵐ[μ] fun z => cirVerticalCurrentValue ν rate hT ξ e b t z 1 0) ∧
      ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative j heavy (g t) (0 : H) := by
  intro K
  obtain ⟨v,hS,hX,hY,hN⟩ := exists_cirClosedEnergyGraph_reference_norm hν hr j heavy
  let c := ContinuousMap.const Θ v
  let u := clampedContinuousTimeToLp hT c
  have hu : ∀ᵐ t ∂τ, u t = v := clampedContinuousTimeToLp_ae hT c
  obtain ⟨F,hF,hval,hder⟩ :=
    exists_cirPhysicalPerturbedVerticalCurrent hν hr j heavy hT ξ he hb hd hc
  refine ⟨F u,?_,?_,?_⟩
  · have hc' : ‖c‖ ≤ ‖v‖ := (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => le_rfl
    have hu' := (norm_clampedContinuousTimeToLp_le hT c).trans
      (mul_le_mul_of_nonneg_left (hc'.trans_eq hN) (Real.sqrt_nonneg _))
    exact (F.le_opNorm u).trans (mul_le_mul hF hu' (norm_nonneg _) ((norm_nonneg _).trans hF))
  · have hY' : Y v =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) :=
      (Lp.coeFn_zero ℝ 2 μ).mono fun z hz => (congrArg (fun w : H => w z) hY).trans hz
    filter_upwards [hval u,hu] with t ht htv
    exact ht.trans ((hS.and hY').mono fun z hz =>
      congrArg₂ (cirVerticalCurrentValue ν rate hT ξ e b t z)
        ((congrArg (fun w : V => S w z) htv).trans hz.1)
        ((congrArg (fun w : V => Y w z) htv).trans hz.2))
  · exact verticalReference_ae_zero F (cirFluxHasWeakPriceDerivative j heavy) u
      (hder u 0 (verticalReference_weakTests hν hr j heavy v hX u hu))

end DufetelleMath.MathematicalFinance
