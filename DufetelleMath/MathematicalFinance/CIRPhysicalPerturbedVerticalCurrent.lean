/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorDiffusionIncrement
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalFluxTime

/-! The normalized vertical current with the manuscript's factor coefficients. -/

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

local notation "E" => (Lp V 2 τ : Type)
local notation "P" => (Lp H 2 τ : Type)
local notation "J[" ξ "," e "]" => cirFactorDiffusionIncrement ξ e
local notation "D₁[" ξ "," e "]" => cirFactorEulerIncrement ξ e

private theorem current_formula (ν rate q d e u v y : ℝ) (hy : 0 < y) :
    (1/2 : ℝ)*q*v + (ν/2*q+d-e)*((Real.sqrt y)⁻¹*u) +
      (-(rate/2)*q-e)*(Real.sqrt y*u) =
    q/2*v + ((ν-rate*y)*q/2+d-(1+y)*e)/Real.sqrt y*u := by
  have hn := (Real.sqrt_pos.mpr hy).ne'
  field_simp [hn]
  ring_nf
  rw [Real.sq_sqrt hy.le]
  ring

private theorem current_budget (ν rate C : ℝ) :
    cirVerticalCurrentBudget ν rate (1/2*C) (ν/2*C+C+C) (rate/2*C+C) =
      cirPerturbedVerticalFluxConstant ν rate * C := by
  unfold cirVerticalCurrentBudget cirHardyMultiplierBudget cirPerturbedVerticalFluxConstant
  simp only [Bool.false_eq_true,ite_false,ite_true]
  ring

/-- On either weight, the exact vertical current divided by √y. The coefficient
space controls the Euler derivative of the volatility perturbation, and the same
operator works on all consecutive weak price coordinates. -/
theorem exists_cirPhysicalPerturbedVerticalCurrent (hT : 0 ≤ T) (ξ : ℝ)
    {e b : Θ → ℝ → ℝ} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    ∃ F : E →L[ℝ] P,
      ‖F‖ ≤ cirPerturbedVerticalFluxConstant ν rate * max ε (ξ^2*((2+ε)*ε)) ∧
      (∀ u, ∀ᵐ t ∂τ, F u t =ᵐ[μ] fun z =>
        let s := projIcc 0 T hT t
        let q := J[ξ,e] s z.2
        q/2*Y (u t) z + ((ν-rate*z.2)*q/2+z.2*deriv (J[ξ,e] s) z.2/2-(1+z.2)*b s z.2) /
          Real.sqrt z.2 * S (u t) z) ∧
      ∀ u v, (∀ φ : cirInteriorTests, (X φ).compLpL 2 τ v = (D φ).compLpL 2 τ u) →
        ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative j heavy (F u t) (F v t) := by
  let C := max ε (ξ^2*((2+ε)*ε))
  have h := cirFactorDiffusionIncrement_bounds ξ he hd hc
  have hq : IsCIRFactorCoefficient J[ξ,e] C := h.1.mono (le_max_right _ _)
  have heul : IsCIRFactorCoefficient D₁[ξ,e] C := h.2.mono (le_max_right _ _)
  have hβ : IsCIRFactorCoefficient b C := hb.mono (le_max_left _ _)
  have h₀ : IsCIRFactorCoefficient (T := T) (fun _ _ => 1/2) (1/2) :=
    (IsCIRFactorCoefficient.const _).mono (by norm_num)
  have h₁ : IsCIRFactorCoefficient (T := T) (fun _ _ => ν/2) (ν/2) :=
    (IsCIRFactorCoefficient.const _).mono (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)])
  have h₂ : IsCIRFactorCoefficient (T := T) (fun _ _ => -(rate/2)) (rate/2) :=
    (IsCIRFactorCoefficient.const _).mono (by rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity)])
  have op := exists_cirBochnerVerticalCurrent hν hr j heavy hT (h₀.mul hq)
    (((h₁.mul hq).add heul).sub hβ) ((h₂.mul hq).sub hβ)
  refine op.elim fun F hF => ⟨F,hF.1.trans_eq (current_budget ν rate C),?_,hF.2.2⟩
  intro u
  refine (hF.2.1 u).mono fun t ht => ht.trans ?_
  let s := projIcc 0 T hT t
  refine (cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy).mono fun z hz => ?_
  have eq := current_formula ν rate (J[ξ,e] s z.2) (D₁[ξ,e] s z.2) (b s z.2)
    (S (u t) z) (Y (u t) z) z.2 hz
  exact eq.trans (congrArg (fun r => J[ξ,e] s z.2/2*Y (u t) z +
    ((ν-rate*z.2)*J[ξ,e] s z.2/2+r-(1+z.2)*b s z.2)/Real.sqrt z.2*S (u t) z)
      (cirFactorEulerIncrement_eq ξ he s z.2 hz))

end DufetelleMath.MathematicalFinance
