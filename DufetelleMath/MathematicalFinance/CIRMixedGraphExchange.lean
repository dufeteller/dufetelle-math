/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalCovarianceFactor
import DufetelleMath.MathematicalFinance.CIRMixedCurrentIdentity
import DufetelleMath.MathematicalFinance.CIRMixedVerticalForm

/-! The two representations of the mixed covariance agree on the closed light graph. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "C[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "T" => cirInteriorTestOnGraph ν rate μ
local notation "F" => cirCovarianceFlux hν hr j false
local notation "A" => cirCovarianceTest hν hr j false
local notation "M" => lpTopMultiplier μ 2
local notation "X[" L "]" => cirEnergyFluxTestCoordinate hν hr j false false
  (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)

private theorem mixedHorizontalScalar {ν rate y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 < y)
    (b k u v p q : ℝ) :
    let m := rate*y/ν
    b * (1 / Real.sqrt (rate/ν) * (Real.sqrt y * p) + (ν-rate*y) * u / Real.sqrt m) *
      (Real.sqrt m * q + k * Real.sqrt m * v) =
    b * (y * p + (ν-rate*y)*u) * (q + k*v) := by
  intro m
  have hd := (Real.sqrt_pos.mpr (div_pos hr hν)).ne'
  have hm := (Real.sqrt_pos.mpr (div_pos (mul_pos hr hy) hν)).ne'
  have he : Real.sqrt m = Real.sqrt (rate/ν) * Real.sqrt y := by
    rw [show m = rate/ν*y by unfold m; ring, Real.sqrt_mul (div_nonneg hr.le hν.le)]
  have hs : (1 / Real.sqrt (rate/ν) * (Real.sqrt y * p)) * Real.sqrt m = y*p := by
    rw [he]
    calc
      _ = (1 / Real.sqrt (rate/ν) * Real.sqrt (rate/ν)) * (Real.sqrt y)^2 * p := by ring
      _ = _ := by rw [Real.sq_sqrt hy.le,div_mul_cancel₀ _ hd,one_mul]
  rw [show Real.sqrt m * q + k * Real.sqrt m * v = Real.sqrt m * (q + k*v) by ring,
    ← mul_assoc, mul_assoc b, add_mul, hs, div_mul_cancel₀ _ hm]

private theorem mixedHorizontal_on_tests (c L : B) {c₀ l : ℝ → ℝ}
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hl : ∀ᵐ z ∂μ, L z = l z.1) (u v : cirInteriorTests) :
    A L (M c (F (T u))) (T v) =
    ∫ z, c₀ z.1 * (z.2 * fderiv ℝ u.val z (0,1) + (ν - rate*z.2)*u.val z) *
      (fderiv ℝ v.val z (1,0) + l z.1*v.val z) ∂μ := by
  have hm : M c (F (T u)) =ᵐ[μ] fun z => c z * F (T u) z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable c) (ae_norm_le_Lp_top c) (F (T u))
  have hf : F (T u) =ᵐ[μ] fun z =>
      (0 : B) z/2*C[1] (T u) z + oneLpTop μ z/Real.sqrt (rate/ν)*C[2] (T u) z +
        ((0 : B) z*(rate*z.2/ν)+oneLpTop μ z*(ν-rate*z.2))*C[0] (T u) z/Real.sqrt (rate*z.2/ν) :=
    cirLocalHorizontalFlux_ae hν hr j false 0 0 (oneLpTop μ) (T u)
  have ht : X[L] (T v) =ᵐ[μ] fun z =>
      C[1] (T v) z + L z * Real.sqrt (rate*z.2/ν) * C[0] (T v) z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false false (Lp.aestronglyMeasurable L)
      (ae_norm_le_Lp_top L) (T v)
  change ⟪M c (F (T u)), X[L] (T v)⟫_ℝ = _
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  refine integral_congr_ae ?_
  filter_upwards [hc,hl,hm,hf,ht,oneLpTop_ae μ,Lp.coeFn_zero ℝ ⊤ μ,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,
    cirClosedEnergyGraph_component_on_test ν rate μ 0 u,
    cirClosedEnergyGraph_component_on_test ν rate μ 2 u,
    cirClosedEnergyGraph_component_on_test ν rate μ 0 v,
    cirClosedEnergyGraph_component_on_test ν rate μ 1 v] with z h₁ h₂ hb hF hT ho hz hy hu hp hv hq
  change C[0] (T u) z = u.val z at hu
  change C[2] (T u) z = Real.sqrt z.2 * fderiv ℝ u.val z (0,1) at hp
  change C[0] (T v) z = v.val z at hv
  change C[1] (T v) z = Real.sqrt (rate*z.2/ν) * fderiv ℝ v.val z (1,0) at hq
  change (0 : B) z = 0 at hz
  rw [hb,hF,hT,h₁,h₂,hu,hp,hv,hq,ho,hz,zero_div,zero_mul,zero_add,zero_mul,zero_add,one_mul]
  exact mixedHorizontalScalar (zero_lt_one.trans hν) hr hy _ _ _ _ _ _

/-- The factor divergence of the price derivative realizes exactly the
covariance part of the local form, for arbitrary states and tests of finite
light energy. Only the price derivative of the covariance is used. -/
theorem cirMixedVerticalForm_eq_covariance (c D L : B) {c₀ q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μ, c z = c₀ z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) :
    cirMixedVerticalForm hν hr j c D = (A L).comp ((M c).comp F) := by
  let P := cirMixedVerticalForm hν hr j c D
  let Q := (A L).comp ((M c).comp F)
  change P = Q
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u
    (isClosed_eq P.continuous Q.continuous) ?_
  intro f
  apply ContinuousLinearMap.ext
  intro v
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on v
    (isClosed_eq (P (T f)).continuous (Q (T f)).continuous) ?_
  intro g
  have he := (cirMixedVerticalForm_on_tests hν hr j c D
    (D₀ := fun x => deriv c₀ x + c₀ x * q x) ec ed f g).1
  have hh := mixedHorizontal_on_tests hν hr j c L
    (l := fun x => cirPriceBandScore j x - q x) ec el f g
  exact he.trans ((cirMixedCurrent_on_tests (zero_lt_one.trans hν) hr j hc hq f g).symm.trans hh.symm)

/-- The exchange is an equality of continuous forms, with arbitrary unchanged
price and vertical coefficients. -/
theorem cirLocalSpatialForm_sub_eq_mixedVerticalForm (ξ : ℝ) (a b c d D L σ r : B)
    {c₀ q : ℝ → ℝ} (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μ, (c-d) z = c₀ z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) :
    cirLocalSpatialForm hν hr ξ j false a b c L σ r -
      cirLocalSpatialForm hν hr ξ j false a b d L σ r =
    cirMixedVerticalForm hν hr j (c-d) D :=
  (cirLocalSpatialForm_sub_covariance hν hr j false ξ a b c d L σ r).trans
    (cirMixedVerticalForm_eq_covariance hν hr j (c-d) D L hc hq ec ed el).symm

end DufetelleMath.MathematicalFinance
