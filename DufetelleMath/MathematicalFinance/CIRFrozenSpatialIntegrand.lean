/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorAdjointTests
import DufetelleMath.MathematicalFinance.CIRGeneratorFluxAlgebra
import DufetelleMath.MathematicalFinance.CIRLightFluxEquation

/-! Pointwise decomposition of the frozen spatial form on a physical test. -/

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
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

/-- The three graph coordinates of the joint physical test. -/
def IsCIRGeneratorProbe (F : ℝ → ℝ) (φ : X) (v : V) : Prop :=
  ∀ᵐ z ∂μ, S[0] v z = F z.1 * φ z ∧
    S[1] v z = Real.sqrt (rate*z.2/ν) * (deriv F z.1 * φ z + F z.1 * dx φ z) ∧
    S[2] v z = Real.sqrt z.2 * (F z.1 * dy φ z)

/-- Physical coefficients and reference score in the frozen form. -/
def IsCIRGeneratorProfile (A C q F : ℝ → ℝ) (a b c L : B) : Prop :=
  ∀ᵐ z ∂μ, a z = A z.1 ∧ b z = deriv A z.1/2 + A z.1/2*(1+q z.1) ∧
    c z = C z.1 ∧ L z = cirPriceBandScore j z.1 - q z.1 ∧
    deriv F z.1 = -L z * F z.1

/-- The integrand of the light local form, excluding the reaction. -/
noncomputable def cirFrozenSpatialIntegrand (ξ : ℝ) (a b c L : B) (u v : V) (z : Z) :=
  cirLocalHorizontalFlux hν hr j false a b c u z *
    (S[1] v z + L z * Real.sqrt (rate*z.2/ν) * S[0] v z) +
  (ξ^2/2 * S[2] u z) * (S[2] v z + (0 : B) z * Real.sqrt z.2 * S[0] v z)

/-- The flux against the moving test plus the physical generator
is the sum of the price and vertical integration-by-parts terms. -/
theorem cirFrozenSpatialIntegrand_decomposition (ξ : ℝ) (a b c L : B) (u v : V)
    {A C q F : ℝ → ℝ} {φ : X}
    (hA : ContDiff ℝ 1 A) (hF : ContDiff ℝ ∞ F)
    (hp : IsCIRGeneratorProfile j A C q F a b c L) (hv : IsCIRGeneratorProbe j F φ v) :
    ∀ᵐ z ∂μ, cirFrozenSpatialIntegrand hν hr j ξ a b c L u v z +
        S[0] u z * (F z.1 * cirPhysicalSpatialGenerator ν rate ξ A C φ z) =
      cirGeneratorPriceAdjoint j u (fun x => A x/2*F x) φ z +
      cirGeneratorFactorAdjoint j u (fun x => C x*F x) (fun x => ξ^2/2*F x) φ z := by
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,
    cirLocalHorizontalFlux_ae hν hr j false a b c u,hp,hv,Lp.coeFn_zero ℝ ⊤ μ]
    with z hz hu hp' hv' hzero
  have hn := zero_lt_one.trans hν
  have hs : Real.sqrt (rate*z.2/ν) ≠ 0 := (Real.sqrt_pos.mpr (div_pos (mul_pos hr hz) hn)).ne'
  have hr' := (Real.sqrt_pos.mpr (div_pos hr hn)).ne'
  have hst : Real.sqrt (rate*z.2/ν) = Real.sqrt (rate/ν)*Real.sqrt z.2 := by
    rw [show rate*z.2/ν = rate/ν*z.2 by ring,Real.sqrt_mul (div_nonneg hr.le hn.le)]
  have hP := cirGeneratorPriceProfile_balance A F (x := z.1) (L := cirPriceBandScore j z.1)
    (q := q z.1) (hA.differentiable (by simp) _) (hF.differentiable (by simp) _)
    (by rw [← hp'.2.2.2.1]; exact hp'.2.2.2.2)
  have hprice : S[1] v z + L z * Real.sqrt (rate*z.2/ν) * S[0] v z =
      Real.sqrt (rate*z.2/ν) * (F z.1 * dx φ z) := by
    rw [hv'.2.1,hv'.1,hp'.2.2.2.2]
    ring
  change (0 : B) z = 0 at hzero
  unfold cirFrozenSpatialIntegrand
  rw [hu,hprice,hv'.2.2,hzero,zero_mul,zero_mul,add_zero,hp'.1,hp'.2.1,hp'.2.2.1]
  exact cirGeneratorFlux_algebra (A z.1) (deriv A z.1/2 + A z.1/2*(1+q z.1)) (C z.1)
    (F z.1) (cirPriceBandScore j z.1) _ (rate*z.2/ν) (ν-rate*z.2) z.2 (ξ^2/2)
    (S[0] u z) (S[1] u z) (S[2] u z) (dx φ z) (dy φ z) (dx (dx φ) z)
    (dy (dx φ) z) (dy (dy φ) z) _ _ _ hs hr' hst hP

end DufetelleMath.MathematicalFinance
