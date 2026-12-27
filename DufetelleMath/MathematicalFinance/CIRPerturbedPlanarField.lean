/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedEnvelopeGrowth
import DufetelleMath.MathematicalFinance.CIRPlanarField

/-! Borel planar field of the four physical coefficients, with time clamped
to the initial interval. -/

open LSV MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis
attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {k : ℕ} (hT : 0 ≤ T) (ν rate a ξ : ℝ)
    {c : ℝ → ℝ → ℝ} {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "V" => cirJointVarianceValue
local notation "cl" => clampTimeInterval hT

def IsCIRPerturbedFieldData (c : ℝ → ℝ → ℝ) (w p : Θ × ℝ → ℝ) : Prop :=
  IsCIRBoundedMultiplier (fun z : State => c z.1 z.2) ∧
  IsCIRBoundedMultiplier w ∧ IsCIRBoundedMultiplier p

/-- The clamped planar field uses the marked price variance, the joint
covariance and the physical factor coefficients, including the perturbations. -/
noncomputable def cirPerturbedPlanarField (e : Param) (h : IsCIRPerturbedFieldData c w p) :
    PlanarCoefficientField := by
  let tx := fun z : ℝ × State => (cl z.1,z.2.1)
  let ty := fun z : ℝ × State => (cl z.1,z.2.2)
  let tz := fun z : ℝ × State => (cl z.1,z.2)
  let v := fun z : ℝ × State => cirMarkedPriceVariance ν rate a w (V e.2.1) (cl z.1) z.2
  let b := fun z : ℝ × State => cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1) (cl z.1) z.2.2
  let d := fun z : ℝ × State => cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1) (cl z.1) z.2.2
  let u := fun z : ℝ × State => cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) p
    (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) (cl z.1) z.2
  have ht : Measurable (fun z : ℝ × State => cl z.1) := (cl).measurable.comp measurable_fst
  have hx : Measurable tx := ht.prodMk measurable_snd.fst
  have hy : Measurable ty := ht.prodMk measurable_snd.snd
  have hz : Measurable tz := ht.prodMk measurable_snd
  have hc := h.1.1.comp ((measurable_subtype_coe.comp ht).prodMk measurable_snd.fst)
  have he := (isCIRBoundedMultiplier_factorDirectionE e.1).1.comp hy
  have hj := (isCIRBoundedMultiplier_jointDirection e.2.1).1.comp hz
  have hr := (isCIRBoundedMultiplier_jointDirection e.2.2).1.comp hz
  have hv : Measurable v := ((measurable_const.mul
    ((measurable_const.mul measurable_snd.snd).div_const ν)).mul
      (measurable_const.add (h.2.1.1.comp hx))).mul (measurable_const.add hj)
  have hb : Measurable b := (measurable_const.mul (measurable_const.sub
    (measurable_const.mul measurable_snd.snd))).add ((measurable_const.add measurable_snd.snd).mul
      ((isCIRBoundedMultiplier_factorDirectionB e.1).1.comp hy))
  have hd : Measurable d := (measurable_const.mul measurable_snd.snd).mul
    ((measurable_const.add he).pow_const (2 : ℕ))
  have hu : Measurable u := ((((hc.add (measurable_const.mul hr)).mul measurable_snd.snd).mul
    (measurable_const.add (h.2.2.1.comp hx))).mul (measurable_const.add he)).mul
      (measurable_const.add hj).sqrt
  refine ⟨![fun z => -(v z/2), b], ![v,u,d], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hv.div_const 2).neg
    · exact hb
  · intro i
    fin_cases i
    · exact hv
    · exact hu
    · exact hd

theorem cirPerturbedPlanarField_generator (e : Param) (h : IsCIRPerturbedFieldData c w p)
    (φ : State → ℝ) (t : ℝ) (z : State) :
    (cirPerturbedPlanarField hT ν rate a ξ e h).generator φ (t,z) =
      cirPerturbedSpatialGenerator ν rate a ξ c w p e (cl t) φ z := by
  rw [PlanarCoefficientField.generator_formula]
  let v := cirMarkedPriceVariance ν rate a w (V e.2.1) (cl t) z
  let b := cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1) (cl t) z.2
  let d := cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1) (cl t) z.2
  let u := cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) p
    (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) (cl t) z
  change -(v/2)*cirPricePartial φ z + b*cirFactorPartial φ z +
    v*cirPricePartial (cirPricePartial φ) z/2 + u*cirFactorPartial (cirPricePartial φ) z +
    d*cirFactorPartial (cirFactorPartial φ) z/2 = _
  unfold cirPerturbedSpatialGenerator v b d u
  ring

end DufetelleMath.MathematicalFinance
