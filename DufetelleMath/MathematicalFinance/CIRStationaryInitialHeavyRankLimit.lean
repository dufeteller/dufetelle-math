/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerRankCovarianceLimit
import DufetelleMath.MathematicalFinance.CIRBochnerPriceMultiplierLimit
import DufetelleMath.MathematicalFinance.CIRStationaryInitialBandEquivalences

/-! Convergence of the stationary heavy rank term at varying light states. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 320000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate T : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T)

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H[" w "]" => cirPhysicalJetPivot ν rate j w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "M[" w "]" => ((Lp H[w] 2 τ : Type) →L[ℝ] (Lp H[w] 2 τ : Type))

local notation "Corr" => C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)
local notation "A" => ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb)
local notation "K[" r "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ r
local notation "L" => cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j

local notation "σ" => cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT

local notation "heavy[" p "]" => cirBochnerPriceCoefficientWeight hν hr j true hT (cirBoundedPriceCoefficientPath j p)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "U" => (Lp (cirPhysicalJetGraph ν rate j false) 2 τ : Type)
local notation "F" => cirPhysicalJetSource ν rate j T true
local notation "R[" c "]" => cirFullHeavyProjectedBochnerLoadMap hν hr j heavy[A] heavy[D] c heavy[L] σ
local notation "mul[" ρ "]" => cirBochnerBoundedPriceMultiplier hν hr j true hT K[ρ]

/-- The nonlocal contribution to the stationary heavy equation. -/
noncomputable def cirStationaryInitialHeavyRankLoadMap (ρ : Corr) : U →L[ℝ] Y[true] :=
  R[heavy[K[ρ]]]

/-- The limiting nonlocal term, with the physical covariance represented by its multiplier. -/
noncomputable def cirStationaryInitialHeavyRankLoadLimit (M : M[true]) : U →L[ℝ] Y[true] :=
  cirFullHeavyProjectedBochnerLoadWithMultiplier hν hr j heavy[A] heavy[D] heavy[L] σ M

/-- Adding the raw horizontal and vertical flux gives the full limiting heavy load. -/
noncomputable def cirStationaryInitialHeavyRankedLimit (M : M[true]) (f : F) (u : G[false]) : Y[true] :=
  cirBochnerTranslatedFluxLoad hν hr j true heavy[L] σ f 0 +
    cirStationaryInitialHeavyRankLoadLimit ha hb hν hr j hT M u.val.1

/-- The projected heavy operators converge on energy states and on the dual tests. -/
theorem hasStrongTransposeLimit_cirStationaryInitialHeavyRankLoadMap
    (ρ : ℕ → Corr) (M : M[true])
    (hM : HasStrongTransposeLimit (fun i => mul[ρ i]) M) :
    HasStrongTransposeLimit (fun i => cirStationaryInitialHeavyRankLoadMap ha hb hν hr ξ j hT (ρ i))
      (cirStationaryInitialHeavyRankLoadLimit ha hb hν hr j hT M) :=
  hasStrongTransposeLimit_cirFullHeavyProjectedBochnerLoadMap hν hr j heavy[A] heavy[D] heavy[L] σ
    (fun i => heavy[K[ρ i]]) M hM

/-- The heavy right side converges for each raw flux and every strongly convergent
sequence of light states. The limit uses the centered part of the limiting light state. -/
theorem tendsto_cirStationaryInitialHeavyRanked
    (ρ : ℕ → Corr) (M : M[true])
    (hM : HasStrongTransposeLimit (fun i => mul[ρ i]) M) :
    ∀ g (u : ℕ → G[false]) x, Tendsto u atTop (𝓝 x) →
      Tendsto (fun i => (cirStationaryInitialJetEquation ha hb hν hr ξ j hT (ρ i)).ranked g (u i))
        atTop (𝓝 (cirStationaryInitialHeavyRankedLimit ha hb hν hr j hT M g x)) := by
  intro g u x hu
  have hs := hasStrongTransposeLimit_cirStationaryInitialHeavyRankLoadMap ha hb hν hr ξ j hT ρ M hM
  have hbnd := exists_uniform_norm_cirFullHeavyProjectedBochnerLoadMap_of_strong hν hr j
    heavy[A] heavy[D] heavy[L] σ (fun i => heavy[K[ρ i]]) M hM
  have hv : Tendsto (fun i => (u i).val.1) atTop (𝓝 x.val.1) :=
    ((show Continuous (fun y : G[false] => y.val.1) from continuous_subtype_val.fst).tendsto x).comp hu
  have hh := hs.apply_tendsto hbnd.choose_spec.2.1 (fun i => (u i).val.1) hv
  exact hh.const_add (cirBochnerTranslatedFluxLoad hν hr j true heavy[L] σ g 0)

end DufetelleMath.MathematicalFinance
