/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenSpatialIntegrand

/-! The frozen local energy operator tested against the physical generator. -/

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

private theorem integral_eq_neg_of_adjoint {α : Type*} [MeasurableSpace α] {ν₀ : Measure α}
    {a b c d : α → ℝ} (h : ∀ᵐ z ∂ν₀, a z + b z = c z + d z)
    (hb : Integrable b ν₀)
    (hc : Integrable c ν₀ ∧ (∫ z, c z ∂ν₀) = 0)
    (hd : Integrable d ν₀ ∧ (∫ z, d z ∂ν₀) = 0) :
    (∫ z, a z ∂ν₀) = -(∫ z, b z ∂ν₀) := by
  have he : a =ᵐ[ν₀] fun z => (c z + d z) - b z := h.mono fun z hz => eq_sub_of_add_eq hz
  refine (integral_congr_ae he).trans ?_
  have hi : Integrable (fun z => c z + d z) ν₀ := hc.1.add hd.1
  rw [integral_sub hi hb,integral_add hc.1 hd.1,hc.2,hd.2,add_zero,zero_sub]

theorem cirFrozenSpatialIntegrand_integral (ξ : ℝ) (a b c L : B) (u v : V)
    {A C q F : ℝ → ℝ} {φ : X}
    (hA : ContDiff ℝ 1 A) (hC : Continuous C) (hF : ContDiff ℝ ∞ F)
    (hφ : IsCIRGeneratorTest φ)
    (hp : IsCIRGeneratorProfile j A C q F a b c L) (hv : IsCIRGeneratorProbe j F φ v) :
    (∫ z, cirFrozenSpatialIntegrand hν hr j ξ a b c L u v z ∂μ) =
      -(∫ z, S[0] u z * (F z.1 * cirPhysicalSpatialGenerator ν rate ξ A C φ z) ∂μ) := by
  have he := cirFrozenSpatialIntegrand_decomposition hν hr j ξ a b c L u v hA hF hp hv
  have hP : ContDiff ℝ 1 (fun x => A x/2*F x) :=
    (hA.div_const 2).mul (hF.of_le (by simp))
  have hK : Continuous (fun x => C x*F x) := hC.mul hF.continuous
  have hR : Continuous (fun x => ξ^2/2*F x) := continuous_const.mul hF.continuous
  have hg := hφ.generator ν rate ξ hA.continuous hC
  have ht : MemLp (fun z : Z => F z.1 * cirPhysicalSpatialGenerator ν rate ξ A C φ z) 2 μ :=
    ((hF.continuous.comp continuous_fst).mul hg.1).memLp_of_hasCompactSupport hg.2.mul_left
  exact integral_eq_neg_of_adjoint he ((Lp.memLp (S[0] u)).integrable_mul ht)
    (cirGeneratorPriceAdjoint_integral hν hr j u hP hφ)
    (cirGeneratorFactorAdjoint_integral hν hr j u hK hR hφ)

/-- The form equals the negative physical generator plus the time score
of the reference paired with the same test. -/
theorem cirLocalSpatialForm_generator (ξ : ℝ) (a b c L r : B) (u v : V) (D : H)
    {A C q F : ℝ → ℝ} {φ : X}
    (hA : ContDiff ℝ 1 A) (hC : Continuous C) (hF : ContDiff ℝ ∞ F)
    (hφ : IsCIRGeneratorTest φ)
    (hp : IsCIRGeneratorProfile j A C q F a b c L) (hv : IsCIRGeneratorProbe j F φ v)
    (hd : ∀ᵐ z ∂μ, D z = r z * S[0] v z) :
    cirLocalSpatialForm hν hr ξ j false a b c L 0 r u v =
      -(∫ z, S[0] u z * (F z.1 * cirPhysicalSpatialGenerator ν rate ξ A C φ z) ∂μ) +
        inner ℝ (S[0] u) D := by
  refine (cirLocalSpatialForm_integral hν hr ξ j false a b c L 0 r u v).trans ?_
  refine congrArg₂ (· + ·) (cirFrozenSpatialIntegrand_integral hν hr j ξ a b c L u v
    hA hC hF hφ hp hv) ?_
  rw [L2.inner_def]
  refine integral_congr_ae (hd.mono fun z hz => ?_)
  change r z * S[0] u z * S[0] v z = inner ℝ (S[0] u z) (D z)
  rw [Real.inner_apply,hz]
  ring

end DufetelleMath.MathematicalFinance
