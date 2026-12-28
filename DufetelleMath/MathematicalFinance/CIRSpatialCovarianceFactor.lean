/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankCovarianceFactor
import Foundations.Analysis.ZeroTraceStrongMultiplierLimit
import DufetelleMath.MathematicalFinance.CIRBochnerPriceMultiplierLimit
import DufetelleMath.MathematicalFinance.CIRStationaryInitialBandEquivalences
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! Strong convergence of the local heavy and full light zero-trace diagonals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 320000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V[" w "]" => cirPhysicalJetGraph ν rate j w
local notation "H[" w "]" => cirPhysicalJetPivot ν rate j w
local notation "W[" w "]" => cirPhysicalJetCoefficient ν rate j T w
local notation "B[" w "]" => (Lp ℝ ⊤ μ[w] : Type)
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "M[" w "]" => ((Lp H[w] 2 τ : Type) →L[ℝ] (Lp H[w] 2 τ : Type))
local notation "m[" w "]" => lpTopMultiplier μ[w] 2
local notation "Q[" w "," l "]" => cirCovarianceTest hν hr j w l
local notation "J[" w "]" => cirPhysicalJetMass ν rate j w
local notation "F[" w "]" => cirCovarianceFlux hν hr j w
local notation "Heavy" => cirBochnerTranslatedSpatialForm hν hr ξ j true false
local notation "Light" => cirFullLinearizedBochnerSpatialForm hν hr ξ j

section HeavyWeight

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

theorem cirHeavySpatialForm_sub_zero_covariance_ae (a D c L σ q : W[true])
    (l : B[true]) (hL : ∀ᵐ t ∂τ, L t = l) :
    ∀ᵐ t ∂τ, ∀ x : V[true], Heavy a D c L σ q 0 t x - Heavy a D 0 L σ q 0 t x =
      Q[true,l] (m[true] (c t) (F[true] x)) := by
  filter_upwards [cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false a D c L σ q 0,
    cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false a D 0 L σ q 0,
    Lp.coeFn_zero B[true] ⊤ τ,hL] with t ht ht₀ hz hl
  have he : Heavy a D c L σ q 0 t =
      cirLocalSpatialForm hν hr ξ j true (a t) (D t) (c t) l (σ t) (q t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,
      Bool.false_eq_true,ite_false,hl] using ht
  have he₀ : Heavy a D 0 L σ q 0 t =
      cirLocalSpatialForm hν hr ξ j true (a t) (D t) 0 l (σ t) (q t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,
      Bool.false_eq_true,ite_false,hl,show (0 : W[true]) t = 0 from hz] using ht₀
  intro x
  rw [he,he₀]
  exact DFunLike.congr_fun
    (cirLocalSpatialForm_sub_zero_covariance hν hr j true ξ (a t) (D t) (c t) l (σ t) (q t)) x

end HeavyWeight

section LightWeight

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- At the light weight the unit-covariance current is corrected by the
centered rank-one projection on the same state. -/
noncomputable def cirFullLightCovarianceFlux : V[false] →L[ℝ] H[false] :=
  F[false] - cirLightRankCovarianceFlux hν hr j

local notation "R" => cirFullLightCovarianceFlux hν hr j

theorem cirFullLinearizedSpatialForm_sub_zero_covariance_apply (a D c L q : B[false])
    (x : V[false]) :
    cirFullLinearizedSpatialForm hν hr j ξ a D c L q x -
      cirFullLinearizedSpatialForm hν hr j ξ a D 0 L q x =
      Q[false,L] (m[false] c (R x)) := by
  let A (b : B[false]) := cirFullLinearizedSpatialForm hν hr j ξ a D b L q x
  let P (b : B[false]) := cirFullLightProjectedRankSource hν hr j a D b L x
  let Z (b : B[false]) := cirLocalSpatialForm hν hr ξ j false a D b L 0 q x
  have he (b : B[false]) : A b + P b = Z b :=
    DFunLike.congr_fun (cirFullLinearizedSpatialForm_add_projectedRank_eq_local hν hr j ξ a D b L q) x
  have hz : Z c - Z 0 = Q[false,L] (m[false] c (F[false] x)) :=
    DFunLike.congr_fun (cirLocalSpatialForm_sub_zero_covariance hν hr j false ξ a D c L 0 q) x
  have hp : P c - P 0 = Q[false,L] (m[false] c (cirLightRankCovarianceFlux hν hr j x)) :=
    DFunLike.congr_fun (cirFullLightProjectedRankSource_sub_zero_covariance hν hr j a D c L) x
  change A c - A 0 = Q[false,L] (m[false] c (F[false] x - cirLightRankCovarianceFlux hν hr j x))
  rw [map_sub,map_sub,← hz,← hp,← he c,← he 0]
  abel

theorem cirLightSpatialForm_sub_zero_covariance_ae (a D c L q : W[false])
    (l : B[false]) (hL : ∀ᵐ t ∂τ, L t = l) :
    ∀ᵐ t ∂τ, ∀ x : V[false], Light a D c L q t x - Light a D 0 L q t x =
      Q[false,l] (m[false] (c t) (R x)) := by
  filter_upwards [cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a D c L q,
    cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a D 0 L q,Lp.coeFn_zero B[false] ⊤ τ,hL]
    with t ht ht₀ hz hl
  intro x
  change (0 : W[false]) t = 0 at hz
  rw [ht,ht₀,hz,hl]
  exact cirFullLinearizedSpatialForm_sub_zero_covariance_apply hν hr ξ j (a t) (D t) (c t) l (q t) x

end LightWeight

end DufetelleMath.MathematicalFinance
