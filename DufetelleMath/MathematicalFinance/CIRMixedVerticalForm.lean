/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity
import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection

/-! Vertical representation of the mixed covariance term on the light energy graph. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "C[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "S" => cirClosedEnergyGraph_hardyMul hν hr j false false
local notation "M" => lpTopMultiplier μ 2
local notation "d" => Real.sqrt (rate/ν)
local notation "T" => cirInteriorTestOnGraph ν rate μ

/-- The two normalized terms of the vertical mixed current. The Hardy map
controls the unbounded square-root factor in the second term. -/
noncomputable def cirMixedVerticalFlux (c D : B) : V →L[ℝ] H :=
  d⁻¹ • (M c).comp C[1] + (M D).comp S

local notation "F" => cirMixedVerticalFlux hν hr j

/-- Almost-everywhere formula for the vertical current in the light pivot. -/
theorem cirMixedVerticalFlux_ae (c D : B) (u : V) :
    F c D u =ᵐ[μ] fun z => c z / d * C[1] u z + D z * Real.sqrt z.2 * C[0] u z := by
  let A := M c (C[1] u)
  let L := M D (S u)
  have hc : A =ᵐ[μ] fun z => c z * C[1] u z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable c) (ae_norm_le_Lp_top c) (C[1] u)
  have hD : L =ᵐ[μ] fun z => D z * S u z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable D) (ae_norm_le_Lp_top D) (S u)
  change (d⁻¹ • A + L : H) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (d⁻¹ • A) L, Lp.coeFn_smul d⁻¹ A, hc, hD,
    cirClosedEnergyGraph_hardyMul_ae hν hr j false false u] with z h hs ha hl hS
  change S u z = Real.sqrt z.2 * C[0] u z at hS
  rw [h, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, ha, hl, hS, div_eq_mul_inv]
  ring

/-- Pair the current with the weighted vertical derivative of the test state. -/
noncomputable def cirMixedVerticalForm (c D : B) : V →L[ℝ] V →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ V H ℝ).flip C[2]).comp (innerSL ℝ)).comp (F c D)

local notation "A" => cirMixedVerticalForm hν hr j

theorem cirMixedVerticalForm_apply (c D : B) (u v : V) :
    A c D u v = ⟪F c D u, C[2] v⟫_ℝ := rfl

theorem cirMixedVerticalForm_integral_flux (c D : B) (u v : V) :
    A c D u v = ∫ z, F c D u z * C[2] v z ∂μ := by
  rw [cirMixedVerticalForm_apply, L2.inner_def]
  simp only [Real.inner_apply]

include hν hr in
/-- Integrability on the full closed energy graph follows from the two pivot norms. -/
theorem integrable_cirMixedVerticalForm (c D : B) (u v : V) :
    Integrable (fun z => (c z / d * C[1] u z + D z * Real.sqrt z.2 * C[0] u z) * C[2] v z) μ := by
  refine ((Lp.memLp (F c D u)).integrable_mul (Lp.memLp (C[2] v))).congr ?_
  exact (cirMixedVerticalFlux_ae hν hr j c D u).mono fun z hz => congrArg (· * C[2] v z) hz

/-- Integral of the vertical mixed form on arbitrary physical energy states. -/
theorem cirMixedVerticalForm_integral (c D : B) (u v : V) :
    A c D u v = ∫ z, (c z / d * C[1] u z + D z * Real.sqrt z.2 * C[0] u z) * C[2] v z ∂μ := by
  rw [cirMixedVerticalForm_integral_flux]
  exact integral_congr_ae ((cirMixedVerticalFlux_ae hν hr j c D u).mono fun z hz =>
    congrArg (· * C[2] v z) hz)

private theorem mixedVerticalScalar {ν rate y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 ≤ y)
    (b q p u v : ℝ) :
    (b / Real.sqrt (rate/ν) * (Real.sqrt (rate*y/ν) * p) + q * Real.sqrt y * u) *
      (Real.sqrt y * v) = y * (b * p + q * u) * v := by
  have hd := (Real.sqrt_pos.mpr (div_pos hr hν)).ne'
  have e : Real.sqrt (rate*y/ν) = Real.sqrt (rate/ν) * Real.sqrt y := by
    rw [show rate*y/ν = rate/ν*y by ring, Real.sqrt_mul (div_nonneg hr.le hν.le)]
  have he : b / Real.sqrt (rate/ν) * (Real.sqrt (rate*y/ν) * p) = b * (Real.sqrt y * p) := by
    rw [e, mul_assoc (Real.sqrt (rate/ν)), ← mul_assoc, div_mul_cancel₀ b hd]
  rw [he]
  calc
    _ = (Real.sqrt y)^2 * (b * p + q * u) * v := by ring
    _ = _ := by rw [Real.sq_sqrt hy]

/-- On compact interior tests the vertical form has the ordinary mixed integrand.
Only the almost-everywhere identities for the two bounded coefficient classes enter. -/
theorem cirMixedVerticalForm_on_tests (c D : B) {c₀ D₀ : ℝ → ℝ}
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hD : ∀ᵐ z ∂μ, D z = D₀ z.1)
    (u v : cirInteriorTests) :
    A c D (T u) (T v) = (∫ z, z.2 * (c₀ z.1 * fderiv ℝ u.val z (1,0) + D₀ z.1 * u.val z) *
      fderiv ℝ v.val z (0,1) ∂μ) ∧
    Integrable (fun z => z.2 * (c₀ z.1 * fderiv ℝ u.val z (1,0) + D₀ z.1 * u.val z) *
      fderiv ℝ v.val z (0,1)) μ := by
  have he : (fun z => (c z / d * C[1] (T u) z + D z * Real.sqrt z.2 * C[0] (T u) z) *
      C[2] (T v) z) =ᵐ[μ] fun z =>
      z.2 * (c₀ z.1 * fderiv ℝ u.val z (1,0) + D₀ z.1 * u.val z) * fderiv ℝ v.val z (0,1) := by
    filter_upwards [hc,hD,cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,
      cirClosedEnergyGraph_component_on_test ν rate μ 0 u,
      cirClosedEnergyGraph_component_on_test ν rate μ 1 u,
      cirClosedEnergyGraph_component_on_test ν rate μ 2 v] with z h₁ h₂ hy hu hx hv
    change C[0] (T u) z = u.val z at hu
    change C[1] (T u) z = Real.sqrt (rate*z.2/ν) * fderiv ℝ u.val z (1,0) at hx
    change C[2] (T v) z = Real.sqrt z.2 * fderiv ℝ v.val z (0,1) at hv
    rw [hu,hx,hv,h₁,h₂]
    exact mixedVerticalScalar (zero_lt_one.trans hν) hr hy.le _ _ _ _ _
  exact ⟨(cirMixedVerticalForm_integral hν hr j c D (T u) (T v)).trans (integral_congr_ae he),
    (integrable_cirMixedVerticalForm hν hr j c D (T u) (T v)).congr he⟩

end DufetelleMath.MathematicalFinance
