/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMixedGraphExchange
import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps
import DufetelleMath.MathematicalFinance.CIRLightFluxEquation
import DufetelleMath.MathematicalFinance.CIRFullProjectedRankSource
import DufetelleMath.MathematicalFinance.CIRRankProfileLift

/-! Local coefficients and projected rank represented by a price and factor flux pair. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "C[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "F" => cirLocalHorizontalFlux hν hr j false
local notation "A" => cirCovarianceTest hν hr j false
local notation "R[" L "]" => cirPhysicalFluxPairSource hν hr j false L 0

/-- The covariance derivative D is corrected by the reference price score.
Both components have already been divided by their square-root weights. -/
noncomputable def cirLocalDivergencePair (a b c D : B) (u : V) : H × H :=
  (F a b 0 u,cirMixedVerticalFlux hν hr j c D u)

local notation "J" => cirLocalDivergencePair hν hr j

private theorem verticalTest_light (v : V) :
    cirEnergyFluxTestCoordinate hν hr j false true
      (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B)) v = C[2] v := by
  apply Lp.ext
  filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j false true
    (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B)) v,Lp.coeFn_zero ℝ ⊤ μ]
    with z he hz
  change (0 : B) z = 0 at hz
  rw [he,hz,zero_mul,zero_mul,add_zero]
  rfl

/-- Testing the two divergence channels gives the original horizontal
current, including the factor derivative on the state. -/
theorem cirLocalDivergencePair_source (a b c D L : B) {c₀ q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μ, c z = c₀ z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) (u : V) :
    R[L] (J a b c D u) = A L (F a b c u) := by
  have he : cirMixedVerticalForm hν hr j c D = (A L).comp (F a b c - F a b 0) := by
    rw [cirLocalHorizontalFlux_sub_zero_covariance]
    exact cirMixedVerticalForm_eq_covariance hν hr j c D L hc hq ec ed el
  let Y := cirEnergyFluxTestCoordinate hν hr j false true
    (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B))
  apply ContinuousLinearMap.ext
  intro v
  change A L (F a b 0 u) v + ⟪cirMixedVerticalFlux hν hr j c D u,Y v⟫_ℝ = _
  have hy : Y v = C[2] v := verticalTest_light hν hr j v
  rw [hy,← cirMixedVerticalForm_apply,he]
  change A L (F a b 0 u) v + A L (F a b c u - F a b 0 u) v = A L (F a b c u) v
  rw [map_sub,sub_apply,add_sub_cancel]

local notation "Loc[" ξ "]" => cirLocalSpatialForm hν hr ξ j false

/-- The change of local form is the load of the increment pair. Both
unchanged contributions, including any reaction, cancel. -/
theorem cirLocalDivergencePair_increment (ξ : ℝ) (a b c a' b' c' D L r : B) {c₀ q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μ, (c'-c) z = c₀ z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) (u : V) :
    R[L] (J (a'-a) (b'-b) (c'-c) D u) =
      Loc[ξ] a' b' c' L 0 r u - Loc[ξ] a b c L 0 r u := by
  have he : F (a'-a) (b'-b) (c'-c) = F a' b' c' - F a b c :=
    map_sub (cirLocalHorizontalFluxCoefficientMap hν hr j false) (a',b',c') (a,b,c)
  have h := cirLocalSpatialForm_sub_horizontal hν hr j false ξ a' b' c' a b c L 0 r
  rw [cirLocalDivergencePair_source hν hr j _ _ _ _ _ hc hq ec ed el,he]
  exact DFunLike.congr_fun h.symm u

/-- The same representation on the projected moment profile, with half
the covariance, recovers the full light rank correction. -/
theorem cirLocalDivergencePair_rank (a b c D L : B) {c₀ q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μ, ((1/2 : ℝ) • c) z = c₀ z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) (u : V) :
    R[L] (J a b ((1/2 : ℝ) • c) D (cirProjectedRankProfile hν hr j u)) =
      cirFullLightProjectedRankSource hν hr j a b c L u := by
  let Z := ContinuousLinearMap.id ℝ V - cirClosedConstantMeanLift hν hr j false
  let X := cirEnergyFluxTestCoordinate hν hr j false false
    (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  rw [cirLocalDivergencePair_source hν hr j _ _ _ _ _ hc hq ec ed el,
    ← cirLinearizedRankOneFlux_projected_eq_local]
  apply ContinuousLinearMap.ext
  intro v
  let k := cirLinearizedRankOneFlux hν hr j false a b c (Z u)
  change ⟪k, X v⟫_ℝ = ⟪k, X v⟫_ℝ + ⟪(0 : H),0⟫_ℝ
  rw [inner_zero_left,add_zero]

/-- At the stationary center the vertical derivative and the reaction
vanish. The full defect is therefore the unit-state divergence pair. -/
theorem cirLocalDivergencePair_constant (ξ : ℝ) (a b c D L : B) {c₀ q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μ, c z = c₀ z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) (U : V) (hy : C[2] U = 0) :
    R[L] (J a b c D U) = Loc[ξ] a b c L 0 0 U := by
  have hz : lpTopMultiplier μ 2 (0 : B) (C[0] U) = 0 := by
    rw [map_zero]
    rfl
  rw [cirLocalDivergencePair_source hν hr j _ _ _ _ _ hc hq ec ed el]
  apply ContinuousLinearMap.ext
  intro v
  let Y := cirEnergyFluxTestCoordinate hν hr j false true
    (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B))
  change A L (F a b c U) v = A L (F a b c U) v + ⟪(ξ^2/2) • C[2] U,Y v⟫_ℝ +
    (⟪lpTopMultiplier μ 2 (0 : B) (C[0] U),C[0] v⟫_ℝ + ⟪(0 : H),0⟫_ℝ)
  rw [hy,smul_zero,hz,inner_zero_left,inner_zero_left,inner_zero_left,add_zero,add_zero,add_zero]

end DufetelleMath.MathematicalFinance
