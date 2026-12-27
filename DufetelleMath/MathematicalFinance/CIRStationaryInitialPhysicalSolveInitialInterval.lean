/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveInitialInterval
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalInitialIntervalPaths
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! Causal matching of the two physical stationary solves. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 520000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance stationaryCausalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance stationaryCausalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

local notation "Θ[" s "]" => Icc (0 : ℝ) s
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)

section Paths

variable {a b ν rate t T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (ξ j : ℝ) (heavy : Bool) (ht : 0 ≤ t) (htT : t ≤ T)
  (ρ : C(Θ[T],BoundedContinuousFunction ℝ ℝ)) (ρ' : C(Θ[t],BoundedContinuousFunction ℝ ℝ))

local notation "hT" => ht.trans htT
local notation "L[" s "," hs "," p "]" => cirBochnerPriceCoefficientWeight (T := s) hν hr j heavy hs
  (cirBoundedPriceCoefficientPath j p)
local notation "D[" s "]" => cirStationaryBoundedPriceDriftPath (T := s) ha (zero_le_one.trans hb)
local notation "C[" p "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ p
local notation "Q[" s "]" => (0 : C(Θ[s],BoundedContinuousFunction ℝ ℝ))
local notation "S[" s "]" => cirStationaryOperatorPriceScorePath (T := s) (zero_le_one.trans hb) j
local notation "A[" s "]" => ContinuousMap.const (Θ[s]) (BoundedContinuousFunction.const ℝ a)
local notation "σ[" s "," hs "]" => cirStationaryVerticalBochnerTestScore (T := s) hν (rate := rate) j heavy hs

/-- All six stationary coefficients agree on a common initial time interval at either weight. -/
theorem cirStationaryInitialPhysicalCoefficients_ae_initialIntervalRestriction
    (hρ : ρ.comp (initialIntervalTimeInclusion htT) = ρ') :
    (L[T,hT,A[T]] =ᵐ[τ[t]] L[t,ht,A[t]]) ∧
    (L[T,hT,D[T]] =ᵐ[τ[t]] L[t,ht,D[t]]) ∧
    (L[T,hT,C[ρ]] =ᵐ[τ[t]] L[t,ht,C[ρ']]) ∧
    (L[T,hT,S[T]] =ᵐ[τ[t]] L[t,ht,S[t]]) ∧
    (σ[T,hT] =ᵐ[τ[t]] σ[t,ht]) ∧ (L[T,hT,Q[T]] =ᵐ[τ[t]] L[t,ht,Q[t]]) := by
  subst ρ'
  let restriction := cirBochnerBoundedPriceCoefficient_ae_initialIntervalRestriction hν hr j heavy ht htT
  exact ⟨restriction _ _ rfl,restriction _ _ rfl,restriction _ _ rfl,restriction _ _ rfl,
    cirStationaryVerticalBochnerTestScore_ae_initialIntervalRestriction hν (rate := rate) j heavy ht htT,
    restriction _ _ rfl⟩

end Paths

variable {a b ν rate t T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  (ht : 0 ≤ t) (htT : t ≤ T) [∀ w : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)]
  (ρ : C(Θ[T],BoundedContinuousFunction ℝ ℝ)) (ρ' : C(Θ[t],BoundedContinuousFunction ℝ ℝ))

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "H[" w "]" => (Lp ℝ 2 μ[w] : Type)
local notation "F[" s "," w "]" => (Lp (H[w] × H[w]) 2 τ[s] : Type)
local notation "J[" w "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[w] 0)
local notation "G[" s "," w "]" => (zeroTraceTimeGraph (μ := τ[s]) J[w] 0 : Type)
local notation "hT" => ht.trans htT
local notation "L[" s "," hs "," w "," p "]" => cirBochnerPriceCoefficientWeight (T := s) hν hr j w hs
  (cirBoundedPriceCoefficientPath j p)
local notation "A[" s "," hs "," w "]" => L[s,hs,w,ContinuousMap.const (Θ[s]) (BoundedContinuousFunction.const ℝ a)]
local notation "D[" s "," hs "," w "]" => L[s,hs,w,cirStationaryBoundedPriceDriftPath (T := s) ha (zero_le_one.trans hb)]
local notation "C[" s "," hs "," w "," p "]" => L[s,hs,w,cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ p]
local notation "S[" s "," hs "," w "]" => L[s,hs,w,cirStationaryOperatorPriceScorePath (T := s) (zero_le_one.trans hb) j]
local notation "Q[" s "," hs "," w "]" => L[s,hs,w,(0 : C(Θ[s],BoundedContinuousFunction ℝ ℝ))]
local notation "σ[" s "," hs "]" => cirStationaryVerticalBochnerTestScore (T := s) hν (rate := rate) j true hs
local notation "light[" s "," hs "," p "]" => cirLightBochnerPriceCoefficient (T := s) hν hr j hs
  (cirBoundedPriceCoefficientPath j p)
local notation "a₀[" s "," hs "]" => light[s,hs,ContinuousMap.const (Θ[s]) (BoundedContinuousFunction.const ℝ a)]
local notation "d₀[" s "," hs "]" => light[s,hs,cirStationaryBoundedPriceDriftPath (T := s) ha (zero_le_one.trans hb)]
local notation "c₀[" s "," hs "," p "]" => light[s,hs,cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ p]
local notation "l₀[" s "," hs "]" => light[s,hs,cirStationaryOperatorPriceScorePath (T := s) (zero_le_one.trans hb) j]
local notation "q₀[" s "," hs "]" => light[s,hs,(0 : C(Θ[s],BoundedContinuousFunction ℝ ℝ))]
local notation "E₀[" s "," hs "," p "]" => cirFullLightEvolution hν hr ξ j
  a₀[s,hs] d₀[s,hs] c₀[s,hs,p] l₀[s,hs] q₀[s,hs]
local notation "K[" s "," hs "," p "]" => cirBochnerTranslatedSpatialForm hν hr ξ j true false
  A[s,hs,true] D[s,hs,true] C[s,hs,true,p] S[s,hs,true] σ[s,hs] Q[s,hs,true] 0
local notation "E₁[" s "," hs "," p "]" => zeroTraceEvolutionOfClass J[true] K[s,hs,p]
local notation "R₀[" s "," hs "," f "]" => cirBochnerTranslatedFluxLoad hν hr j false l₀[s,hs] 0 f 0
local notation "R₁[" s "," hs "," p "," f "," u "]" => cirBochnerTranslatedFluxLoad hν hr j true S[s,hs,true] σ[s,hs] f 0+
  cirFullHeavyProjectedBochnerLoad hν hr j A[s,hs,true] D[s,hs,true] C[s,hs,true,p] S[s,hs,true] σ[s,hs] (u).val.1

/-- The diagonal heavy stationary form is the same on the common initial interval. -/
theorem cirStationaryInitialHeavyForm_ae_initialIntervalRestriction
    (hρ : ρ.comp (initialIntervalTimeInclusion htT) = ρ') : K[T,hT,ρ] =ᵐ[τ[t]] K[t,ht,ρ'] := by
  have hall := cirStationaryInitialPhysicalCoefficients_ae_initialIntervalRestriction
    ha hb hν hr ξ j true ht htT ρ ρ' hρ
  have hμ : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  have he := ae_mono hμ (cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false
    A[T,hT,true] D[T,hT,true] C[T,hT,true,ρ] S[T,hT,true] σ[T,hT] Q[T,hT,true] 0)
  have he₀ := cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false
    A[t,ht,true] D[t,ht,true] C[t,ht,true,ρ'] S[t,ht,true] σ[t,ht] Q[t,ht,true] 0
  filter_upwards [he,he₀,hall.1,hall.2.1,hall.2.2.1,hall.2.2.2.1,hall.2.2.2.2.1,hall.2.2.2.2.2] with s hFull hShort h₀ h₁ h₂ h₃ h₄ h₅
  simp only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] at hFull hShort
  rw [hFull,hShort,h₀,h₁,h₂,h₃,h₄,h₅]

/-- Matching physical flux sources yield the same stationary light and ranked heavy states on the initial interval. -/
theorem cirStationaryInitialPhysicalSolve_initialInterval
    (hρ : ρ.comp (initialIntervalTimeInclusion htT) = ρ')
    (f₀ : F[T,false]) (g₀ : F[t,false]) (hf₀ : (f₀ : ℝ → H[false] × H[false]) =ᵐ[τ[t]] g₀)
    (f₁ : F[T,true]) (g₁ : F[t,true]) (hf₁ : (f₁ : ℝ → H[true] × H[true]) =ᵐ[τ[t]] g₁)
    (g : G[T,false]) (u : G[t,false]) (h : G[T,true]) (v : G[t,true])
    (hi₀ : Function.Injective E₀[t,ht,ρ']) (hi₁ : Function.Injective E₁[t,ht,ρ'])
    (hg : E₀[T,hT,ρ] g = R₀[T,hT,f₀]) (hu : E₀[t,ht,ρ'] u = R₀[t,ht,g₀])
    (hh : E₁[T,hT,ρ] h = R₁[T,hT,ρ,f₁,g]) (hv : E₁[t,ht,ρ'] v = R₁[t,ht,ρ',g₁,u]) :
    zeroTraceInitialIntervalRestriction htT J[false] g = u ∧
      zeroTraceInitialIntervalRestriction htT J[true] h = v := by
  have agree := cirStationaryInitialPhysicalCoefficients_ae_initialIntervalRestriction
    ha hb hν hr ξ j false ht htT ρ ρ' hρ
  simp only [cirBochnerPriceCoefficientWeight_light] at agree
  have hl : zeroTraceInitialIntervalRestriction htT J[false] g = u := by
    refine cirFullLightPhysicalSolve_initialInterval hν hr ξ j htT
      a₀[T,hT] d₀[T,hT] c₀[T,hT,ρ] l₀[T,hT] q₀[T,hT]
      a₀[t,ht] d₀[t,ht] c₀[t,ht,ρ'] l₀[t,ht] q₀[t,ht]
      agree.1 agree.2.1 agree.2.2.1 agree.2.2.2.1 agree.2.2.2.2.2 f₀ g₀ hf₀ g u hi₀ hg hu
  have hw := cirStationaryInitialPhysicalCoefficients_ae_initialIntervalRestriction
    ha hb hν hr ξ j true ht htT ρ ρ' hρ
  refine ⟨hl,?_⟩
  exact cirHeavyRankedPhysicalSolve_initialInterval hν hr ξ j htT
    A[T,hT,true] D[T,hT,true] C[T,hT,true,ρ] S[T,hT,true] σ[T,hT] Q[T,hT,true]
    A[t,ht,true] D[t,ht,true] C[t,ht,true,ρ'] S[t,ht,true] σ[t,ht] Q[t,ht,true]
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 f₁ g₁ hf₁ g u hl h v
    (cirStationaryInitialHeavyForm_ae_initialIntervalRestriction ha hb hν hr ξ j ht htT ρ ρ' hρ) hi₁ hh hv

end DufetelleMath.MathematicalFinance
