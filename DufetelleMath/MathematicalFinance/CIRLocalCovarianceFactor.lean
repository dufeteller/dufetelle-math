/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity
import Foundations.Analysis.LpTopAnalytic

/-! The covariance enters the physical local CIR form through a single bounded multiplier. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "F" => cirLocalHorizontalFlux hν hr j heavy

/-- Fixed physical flux carrying the covariance dependence, at unit covariance. -/
noncomputable def cirCovarianceFlux : V →L[ℝ] H :=
  F 0 0 (oneLpTop μ)

/-- The horizontal test functional, with the price-score correction. -/
noncomputable def cirCovarianceTest (L : B) : H →L[ℝ] V →L[ℝ] ℝ :=
  let X := cirEnergyFluxTestCoordinate hν hr j heavy false
    (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip X).comp (innerSL ℝ)

private theorem localCovarianceAlgebra (a D c d U W S m r k : ℝ) :
    (a/2*U + c/r*W + (D*m + c*k)*S/Real.sqrt m) -
      (a/2*U + d/r*W + (D*m + d*k)*S/Real.sqrt m) =
      (c-d)*(0/2*U + 1/r*W + (0*m + 1*k)*S/Real.sqrt m) := by
  ring

/-- Covariance increments act by multiplication after the fixed unit flux. -/
theorem cirLocalHorizontalFlux_sub_covariance (a D c d : B) :
    F a D c - F a D d =
      (lpTopMultiplier μ 2 (c-d)).comp (cirCovarianceFlux hν hr j heavy) := by
  ext u : 1
  let P := F 0 0 (oneLpTop μ) u
  have hm : lpTopMultiplier μ 2 (c-d) P =ᵐ[μ] fun z => (c-d) z * P z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable (c-d)) (ae_norm_le_Lp_top (c-d)) P
  change F a D c u - F a D d u = lpTopMultiplier μ 2 (c-d) P
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (F a D c u) (F a D d u), hm, Lp.coeFn_sub c d,
    cirLocalHorizontalFlux_ae hν hr j heavy a D c u,
    cirLocalHorizontalFlux_ae hν hr j heavy a D d u,
    cirLocalHorizontalFlux_ae hν hr j heavy 0 0 (oneLpTop μ) u,
    Lp.coeFn_zero ℝ ⊤ μ, oneLpTop_ae μ] with z hF hM hcd hc hd hP h0 h1
  change P z = _ at hP
  change (0 : B) z = 0 at h0
  rw [hF, Pi.sub_apply, hM, hcd, Pi.sub_apply, hc, hd, hP, h0, h1]
  exact localCovarianceAlgebra _ _ _ _ _ _ _ _ _ _

/-- The covariance contribution to the horizontal flux, relative to zero covariance. -/
theorem cirLocalHorizontalFlux_sub_zero_covariance (a D c : B) :
    F a D c - F a D 0 = (lpTopMultiplier μ 2 c).comp (cirCovarianceFlux hν hr j heavy) := by
  rw [cirLocalHorizontalFlux_sub_covariance, sub_zero]

/-- At fixed test scores and reaction the difference of the spatial forms
depends only on the difference of the two horizontal fluxes. -/
theorem cirLocalSpatialForm_sub_horizontal (ξ : ℝ) (a D c a' D' c' L σ q : B) :
    cirLocalSpatialForm hν hr ξ j heavy a D c L σ q -
      cirLocalSpatialForm hν hr ξ j heavy a' D' c' L σ q =
      (cirCovarianceTest hν hr j heavy L).comp (F a D c - F a' D' c') := by
  let Q := cirCovarianceTest hν hr j heavy L
  let Y := cirEnergyFluxTestCoordinate hν hr j heavy true
    (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ)
  let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let R := (((ContinuousLinearMap.compL ℝ V H ℝ).flip Y).comp I).comp G
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let T := cirEnergyFluxForm ((lpTopMultiplier μ 2 q).comp S) 0 S 0
  ext u v
  change (Q (F a D c u) v + R u v + T u v) - (Q (F a' D' c' u) v + R u v + T u v) =
    Q (F a D c u - F a' D' c' u) v
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, map_sub, sub_apply]

/-- At two arbitrary covariance fields the full local form differs by just
one multiplication, between a fixed flux and a fixed test map. -/
theorem cirLocalSpatialForm_sub_covariance (ξ : ℝ) (a D c d L σ q : B) :
    cirLocalSpatialForm hν hr ξ j heavy a D c L σ q -
      cirLocalSpatialForm hν hr ξ j heavy a D d L σ q =
      (cirCovarianceTest hν hr j heavy L).comp
        ((lpTopMultiplier μ 2 (c-d)).comp (cirCovarianceFlux hν hr j heavy)) := by
  rw [cirLocalSpatialForm_sub_horizontal, cirLocalHorizontalFlux_sub_covariance]

/-- The covariance part of the local form factors through the actual energy pivot. -/
theorem cirLocalSpatialForm_sub_zero_covariance (ξ : ℝ) (a D c L σ q : B) :
    cirLocalSpatialForm hν hr ξ j heavy a D c L σ q -
      cirLocalSpatialForm hν hr ξ j heavy a D 0 L σ q =
      (cirCovarianceTest hν hr j heavy L).comp
        ((lpTopMultiplier μ 2 c).comp (cirCovarianceFlux hν hr j heavy)) := by
  rw [cirLocalSpatialForm_sub_covariance, sub_zero]

end DufetelleMath.MathematicalFinance
