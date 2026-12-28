/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointGeneratorIntegrand
import DufetelleMath.MathematicalFinance.CIRVerticalCurrentGenerator

/-! Identification of a joint flux pair with the negative price and mixed generator. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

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

/-- Both channels are integrated against the physical probe. The price
derivative of each joint multiplier disappears from the final generator. -/
theorem cirJointCurrent_generator (a : ℝ) (q c d w p F : P) (b e k l φ : X)
    (L : B) (u v : V) (f : H × H)
    (hc : ContDiff ℝ 1 c) (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p)
    (hd : ∀ x, d x = deriv c x + c x*q x)
    (hF : ContDiff ℝ ∞ F) (hφ : IsCIRGeneratorTest φ)
    (hL : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1 ∧ deriv F z.1 = -L z * F z.1)
    (hv : IsCIRGeneratorProbe j F φ v)
    (hb : IsCIRPriceFibreMultiplier b e) (hk : IsCIRPriceFibreMultiplier k l)
    (hf : IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d
      w (deriv w) p (deriv p) b e k l u f) :
    Integrable (fun z => S[0] u z * (F z.1 * cirJointGeneratorIncrement ν rate a c w p b k φ z)) μ ∧
      cirPhysicalFluxPairSource hν hr j false L 0 f v =
        -(∫ z, S[0] u z * (F z.1 * cirJointGeneratorIncrement ν rate a c w p b k φ z) ∂μ) := by
  let x := cirEnergyFluxTestCoordinate hν hr j false false
    (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L) v
  have hx : x =ᵐ[μ] fun z => S[1] v z + L z * Real.sqrt (rate*z.2/ν) * S[0] v z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false false
      (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L) v
  have hi := (Lp.memLp f.1).integrable_mul ((Lp.memLp x).ae_eq hx)
  have hj := (Lp.memLp f.2).integrable_mul (Lp.memLp (S[2] v))
  have hP : ContDiff ℝ 1 (fun x => a/2*w x*F x) :=
    (contDiff_const.mul hw).mul (hF.of_le (by simp))
  have hK : ContDiff ℝ 1 (fun x => ν/rate*(c x*p x*F x)) :=
    contDiff_const.mul ((hc.mul hp).mul (hF.of_le (by simp)))
  have h₁ := cirJointHorizontalAdjoint_integral hν hr j u hP hb hφ.price
  have h₂ := cirJointHorizontalAdjoint_integral hν hr j u hK hk hφ.factor
  have he := cirJointCurrent_decomposition hν hr j a q c d w p F b e k l φ L u v f
    hc hw hp hd hF hφ hL hv hf
  rw [cirPhysicalFluxPairSource_light_integral]
  refine cirGeneratorIncrement_integral (hi.add hj) ⟨h₁.1.add h₂.1,?_⟩ he
  exact (integral_add h₁.1 h₂.1).trans (by rw [h₁.2,h₂.2,add_zero])

end DufetelleMath.MathematicalFinance
