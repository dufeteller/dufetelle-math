/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalOrbitEnvelope
import Foundations.Analysis.CompactTimePathRestriction
import Foundations.Analysis.TimeContinuousImageGraphInitialInterval

/-! Physical compensated Gaussian coefficient paths are consistent on initial intervals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (ht : 0 ≤ t) (htT : t ≤ T)

local notation "Θ[" s "]" => Icc (0 : ℝ) s
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "inl" => initialIntervalTimeInclusion htT
local notation "hT" => ht.trans htT
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "B" => (Lp ℝ ⊤ (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)
local notation "W" => (Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy) : Type)

/-- The factor-constant Bochner lift commutes with the restriction of a continuous price path. -/
theorem cirBochnerPriceCoefficientWeight_ae_initialIntervalRestriction (p : C(Θ[T],B)) :
    cirBochnerPriceCoefficientWeight hν hr j heavy hT p =ᵐ[τ[t]]
      cirBochnerPriceCoefficientWeight hν hr j heavy ht (p.comp inl) := by
  let P := cirPriceCoefficientLiftWeight hν hr j heavy
  let f : C(Θ[T],W) := ⟨fun s => P (p s),P.continuous.comp p.continuous⟩
  exact boundedBochnerTimePath_ae_initialIntervalRestriction ht htT f

/-- Passing from bounded continuous prices to the Bochner coefficients preserves restriction. -/
theorem cirBochnerBoundedPriceCoefficient_ae_initialIntervalRestriction (p : C(Θ[T],A))
    (q : C(Θ[t],A)) (h : p.comp inl = q) :
    cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j p) =ᵐ[τ[t]]
      cirBochnerPriceCoefficientWeight hν hr j heavy ht (cirBoundedPriceCoefficientPath j q) := by
  subst q
  exact cirBochnerPriceCoefficientWeight_ae_initialIntervalRestriction hν hr j heavy ht htT _

/-- The stationary vertical test score is the same at each horizon on the initial interval. -/
theorem cirStationaryVerticalBochnerTestScore_ae_initialIntervalRestriction :
    cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT =ᵐ[τ[t]]
      cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy ht :=
  boundedBochnerTimePath_ae_initialIntervalRestriction ht htT
    (ContinuousMap.const _ (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy))

variable {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (ξ : ℝ)
local notation "L[" s "," hs "," p "]" => cirBochnerPriceCoefficientWeight (T := s) hν hr j heavy hs
  (cirBoundedPriceCoefficientPath j p)
local notation "D[" s "]" => cirGaussianCompensatedDriftPath (T := s) ha hb
local notation "C[" s "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := s) ha hb ν ξ (ν/rate))
local notation "Q[" s "]" => cirGaussianCompensatedReactionPath (T := s) ha hb
local notation "S[" s "]" => cirGaussianCompensatedOperatorPriceScorePath (T := s) ha hb j
local notation "A[" s "]" => ContinuousMap.const (Θ[s]) (BoundedContinuousFunction.const ℝ a)
local notation "σ[" s "," hs "]" => cirStationaryVerticalBochnerTestScore (T := s) hν (rate := rate) j heavy hs

/-- All six physical compensated coefficients agree on a common initial time interval at either weight. -/
theorem cirCompensatedGaussianPhysicalCoefficients_ae_initialIntervalRestriction :
    (L[T,hT,A[T]] =ᵐ[τ[t]] L[t,ht,A[t]]) ∧
    (L[T,hT,D[T]] =ᵐ[τ[t]] L[t,ht,D[t]]) ∧
    (L[T,hT,C[T]] =ᵐ[τ[t]] L[t,ht,C[t]]) ∧
    (L[T,hT,S[T]] =ᵐ[τ[t]] L[t,ht,S[t]]) ∧
    (σ[T,hT] =ᵐ[τ[t]] σ[t,ht]) ∧ (L[T,hT,Q[T]] =ᵐ[τ[t]] L[t,ht,Q[t]]) := by
  let restriction := cirBochnerBoundedPriceCoefficient_ae_initialIntervalRestriction hν hr j heavy ht htT
  refine ⟨restriction _ _ rfl,restriction _ _ ?_,restriction _ _ ?_,restriction _ _ ?_,
    cirStationaryVerticalBochnerTestScore_ae_initialIntervalRestriction hν (rate := rate) j heavy ht htT,
    restriction _ _ ?_⟩
  · ext s x
    rw [ContinuousMap.comp_apply,cirGaussianCompensatedDriftPath_apply,cirGaussianCompensatedDriftPath_apply]
    rfl
  · ext s x
    change (Real.sqrt a*ξ*Real.sqrt (rate/ν))*
      cirGaussianCompensatedCorrelationPath (T := T) ha hb ν ξ (ν/rate) (inl s) x = _
    change _ = (Real.sqrt a*ξ*Real.sqrt (rate/ν))*
      cirGaussianCompensatedCorrelationPath (T := t) ha hb ν ξ (ν/rate) s x
    rw [cirGaussianCompensatedCorrelationPath_apply,cirGaussianCompensatedCorrelationPath_apply,
      cirGaussianCompensatedDriftPath_apply,cirGaussianCompensatedDriftPath_apply]
    rfl
  · ext s x
    rw [ContinuousMap.comp_apply,cirGaussianCompensatedOperatorPriceScorePath_apply,
      cirGaussianCompensatedOperatorPriceScorePath_apply]
    rfl
  · ext s x
    rw [ContinuousMap.comp_apply,cirGaussianCompensatedReactionPath_apply,cirGaussianCompensatedReactionPath_apply]
    rfl

end DufetelleMath.MathematicalFinance
