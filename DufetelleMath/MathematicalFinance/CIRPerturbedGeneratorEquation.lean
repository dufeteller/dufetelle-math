/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialCorrectionGenerator
import DufetelleMath.MathematicalFinance.CIRGeneratorEquation

/-! Pairing the perturbed evolution with moving generator probes. -/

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

/-- The localized equation uses the scalar part of the frozen operator
and a sum of the three corrections, all on the same total state. -/
def IsCIRPerturbedEquationAt (a ξ : ℝ) (c : ℝ → ℝ → ℝ) (w p : I → ℝ)
    (e : Param) (t : Θ) (F d : ℝ → ℝ) (u : V) (du : V →L[ℝ] ℝ) : Prop :=
  ContDiff ℝ 1 (c t.val) ∧ ContDiff ℝ 1 W[w,t] ∧ ContDiff ℝ 1 W[p,t] ∧
  ∃ (q : ℝ → ℝ) (L : B) (f : H × H),
    (∀ᵐ z ∂μ, L z = cirPriceBandScore 0 z.1 - q z.1 ∧ deriv F z.1 = -L z * F z.1) ∧
    HasCIRSpatialCorrection 0 hT.le a ξ q c w p e t u f ∧
    IsCIRGeneratorEquationAt hν hr ξ (fun x => a*W[w,t] x)
      (fun x => c t.val x*W[p,t] x) F d u (du + R[L] f)

noncomputable def cirPerturbedGeneratorIntegral (a ξ : ℝ) (c : ℝ → ℝ → ℝ) (w p : I → ℝ)
    (e : Param) (t : Θ) (F : ℝ → ℝ) (u : V) (φ : Z → ℝ) : ℝ :=
  ∫ z, S[0] u z * (F z.1 * cirPerturbedSpatialGenerator ν rate a ξ c w p e t φ z) ∂μ

/-- Adding the correction to the time derivative in the frozen equation
subtracts its flux pairing in the generator. -/
theorem IsCIRPerturbedEquationAt.pair {a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : I → ℝ}
    {e : Param} {t : Θ} {F d : ℝ → ℝ} {u : V} {du : V →L[ℝ] ℝ}
    (b v : V) {φ : Z → ℝ} (hφ : IsCIRGeneratorTest φ)
    (hF : ContDiff ℝ ∞ F) (hb : ∀ᵐ z ∂μ, S[0] b z = F z.1)
    (hv : IsCIRGeneratorProbe 0 F φ v)
    (he : IsCIRPerturbedEquationAt hν hr hT a ξ c w p e t F d u du) :
    ∃ D W : H, (∀ᵐ z ∂μ, D z = d z.1) ∧ (∀ᵐ z ∂μ, W z = d z.1 * φ z) ∧
      ⟪S[0] u,W⟫_ℝ = cirPerturbedGeneratorIntegral a ξ c w p e t F u φ - du v := by
  obtain ⟨hc,hw,hp,q,L,f,hL,hf,hu⟩ := he
  obtain ⟨D,W,hD,hW,h⟩ := IsCIRGeneratorEquationAt.pair hν hr b v hφ hF hb hv hu
  have hh := HasCIRSpatialCorrection.generator hν hr 0 hT.le a ξ q c w p e t u v L f
    hc hw hp hF hφ hL hv hf
  refine ⟨D,W,hD,hW,h.trans ?_⟩
  rw [add_apply,add_comm (du v),← sub_sub]
  exact congrArg (· - du v) hh.2.symm

end DufetelleMath.MathematicalFinance
