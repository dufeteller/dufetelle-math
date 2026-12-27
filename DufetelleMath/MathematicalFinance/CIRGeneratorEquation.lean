/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalSpatialGenerator
import DufetelleMath.MathematicalFinance.CIRJointGeneratorCurve
import DufetelleMath.MathematicalFinance.CIRJointGeneratorPairing
import Foundations.Analysis.PivotConservation

/-! Moving reference tests of the physical generator with the full initial trace. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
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

/-- The frozen equation on the total state with the actual price and
mixed profiles and the time derivative d of the density ratio. -/
def IsCIRGeneratorEquationAt (ξ : ℝ) (A C f d : ℝ → ℝ) (u : V)
    (du : V →L[ℝ] ℝ) : Prop :=
  ContDiff ℝ 1 A ∧ Continuous C ∧
  ∃ (q : ℝ → ℝ) (a b c L r : B),
    IsCIRGeneratorProfile 0 A C q f a b c L ∧
    (∀ᵐ z ∂μ, d z.1 = r z * f z.1) ∧
    du + cirLocalSpatialForm hν hr ξ 0 false a b c L 0 r u = 0

/-- The instantaneous generator integral in light coordinates. -/
noncomputable def cirGeneratorIntegral (ξ : ℝ) (A C f : ℝ → ℝ) (u : V) (φ : Z → ℝ) : ℝ :=
  ∫ z, S[0] u z * (f z.1 * cirPhysicalSpatialGenerator ν rate ξ A C φ z) ∂μ

theorem IsCIRGeneratorEquationAt.pair {ξ : ℝ} {A C f d : ℝ → ℝ} {u : V}
    {du : V →L[ℝ] ℝ} (w v : V) {φ : Z → ℝ} (hφ : IsCIRGeneratorTest φ)
    (hf : ContDiff ℝ ∞ f) (hw : ∀ᵐ z ∂μ, S[0] w z = f z.1)
    (hv : IsCIRGeneratorProbe 0 f φ v) (he : IsCIRGeneratorEquationAt hν hr ξ A C f d u du) :
    ∃ D W : H, (∀ᵐ z ∂μ, D z = d z.1) ∧ (∀ᵐ z ∂μ, W z = d z.1 * φ z) ∧
      ⟪S[0] u,W⟫_ℝ = cirGeneratorIntegral ξ A C f u φ - du v := by
  obtain ⟨ha,hc,q,a,b,c,L,r,hp,hd,hu⟩ := he
  let M : H →L[ℝ] H := boundedRealLpMultiplier (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r)
  have hm (x : H) : ∀ᵐ z ∂μ, M x z = r z * x z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r) x
  refine ⟨M (S[0] w),M (S[0] v),?_,?_,?_⟩
  · filter_upwards [hm (S[0] w),hw,hd] with z h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  · filter_upwards [hm (S[0] v),hv,hd] with z h₁ h₂ h₃
    rw [h₁,h₂.1,h₃,mul_assoc]
  have hh : du v + cirLocalSpatialForm hν hr ξ 0 false a b c L 0 r u v = 0 :=
    DFunLike.congr_fun hu v
  have hg := cirLocalSpatialForm_generator hν hr 0 ξ a b c L r u v (M (S[0] v))
    ha hc hf hφ hp hv (hm _)
  rw [hg] at hh
  unfold cirGeneratorIntegral
  exact (show ∀ a b c : ℝ, a + (-b+c) = 0 → c = b-a from
    fun a b c h => by linarith only [h]) _ _ _ hh

end DufetelleMath.MathematicalFinance
