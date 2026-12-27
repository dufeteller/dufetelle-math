/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointHorizontalAdjoint
import DufetelleMath.MathematicalFinance.CIRJointCurrentBalance
import DufetelleMath.MathematicalFinance.CIRFrozenSpatialIntegrand

/-! Divergence of a joint perturbation on the moving physical probe. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "P" => (ℝ → ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

/-- Both channels of one joint horizontal correction, before summation. -/
noncomputable def cirJointGeneratorIncrement (ν rate a : ℝ) (c w p : P) (b k φ : X) (z : Z) :=
  rate*z.2/ν*(a/2)*b z*w z.1*(dx (dx φ) z - dx φ z) +
  c z.1*z.2*k z*p z.1*dy (dx φ) z

/-- Scalar Bochner jets and their derivatives can be replaced simultaneously
by the classical spatial representatives. -/
theorem IsCIRJointCurrent.representatives {a : ℝ} {q c d w w' p p' W R : P} {b e k l : X}
    (u : V) (f : H × H)
    (hf : IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d w w' p p' b e k l u f)
    (hw : w =ᵐ[volume] W) (hw' : w' =ᵐ[volume] deriv W)
    (hp : p =ᵐ[volume] R) (hp' : p' =ᵐ[volume] deriv R) :
    IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d W (deriv W) R (deriv R) b e k l u f := by
  filter_upwards [hf,cirEnergyMeasure_ae_of_price ν rate j false hw,
    cirEnergyMeasure_ae_of_price ν rate j false hw',
    cirEnergyMeasure_ae_of_price ν rate j false hp,
    cirEnergyMeasure_ae_of_price ν rate j false hp'] with z hz h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄] at hz
  exact hz

include hν hr in
/-- The extra horizontal and mixed fluxes pair with the derivatives of
the test after cancellation of the localization score. -/
theorem cirJointCurrent_decomposition (a : ℝ) (q c d w p F : P) (b e k l φ : X)
    (L : B) (u v : V) (f : H × H)
    (hc : ContDiff ℝ 1 c) (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p)
    (hd : ∀ x, d x = deriv c x + c x*q x)
    (hF : ContDiff ℝ ∞ F) (hφ : IsCIRGeneratorTest φ)
    (hL : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1 ∧ deriv F z.1 = -L z * F z.1)
    (hv : IsCIRGeneratorProbe j F φ v)
    (hf : IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d
      w (deriv w) p (deriv p) b e k l u f) :
    ∀ᵐ z ∂μ, (f.1 z * (S[1] v z + L z * Real.sqrt (rate*z.2/ν) * S[0] v z) +
      f.2 z * S[2] v z) + S[0] u z * (F z.1 * cirJointGeneratorIncrement ν rate a c w p b k φ z) =
      cirJointHorizontalAdjoint j u (fun x => a/2*w x*F x) b e (dx φ) z +
      cirJointHorizontalAdjoint j u (fun x => ν/rate*(c x*p x*F x)) k l (dy φ) z := by
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,hL,hv,hf]
    with z hz hL' hv' hf'
  have hf₀ := (hF.differentiable (by simp) z.1).hasDerivAt
  have hp₀ := (hp.differentiable (by simp) z.1).hasDerivAt
  have hc₀ := (hc.differentiable (by simp) z.1).hasDerivAt
  have hw₀ := (hw.differentiable (by simp) z.1).hasDerivAt
  have hP := ((hw₀.const_mul (a/2)).fun_mul hf₀).deriv
  have hK := (((hc₀.fun_mul hp₀).fun_mul hf₀).const_mul (ν/rate)).deriv
  have hX : S[1] v z + L z * Real.sqrt (rate*z.2/ν) * S[0] v z =
      Real.sqrt (rate*z.2/ν) * (F z.1 * dx φ z) := by
    rw [hv'.2.1,hv'.1,hL'.2]
    ring
  have hf₁ := hL'.2
  rw [hL'.1] at hf₁
  unfold cirJointGeneratorIncrement cirJointHorizontalAdjoint cirPriceAdjointSum
  dsimp only
  rw [hf'.1,hf'.2,hd,hX,hv'.2.2,hP,hK,hφ.mixed z,mul_add (F z.1),mul_add (S[0] u z),
    add_add_add_comm]
  exact congrArg₂ (· + ·)
    (cirJointCurrent_price_balance hν hr a (b z) (e z) (w z.1) (deriv w z.1) _ _ _ _
      _ (S[0] u z) (S[1] u z) (dx φ z) (dx (dx φ) z) hz hf₁)
    (cirJointCurrent_mixed_balance hν hr (c z.1) (deriv c z.1) (k z) (l z) (p z.1)
      (deriv p z.1) _ _ _ _ _ (S[0] u z) (S[1] u z) (dy φ z) (dy (dx φ) z) hz hf₁)

end DufetelleMath.MathematicalFinance
