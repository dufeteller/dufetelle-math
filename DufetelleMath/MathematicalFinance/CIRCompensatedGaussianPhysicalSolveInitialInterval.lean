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

/-! Causal matching of the two physical compensated Gaussian solves. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 520000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance compensatedCausalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance compensatedCausalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {a b ν rate t T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  (ht : 0 ≤ t) (htT : t ≤ T) [∀ w : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)]

local notation "Θ[" s "]" => Icc (0 : ℝ) s
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "H[" w "]" => (Lp ℝ 2 μ[w] : Type)
local notation "F[" s "," w "]" => (Lp (H[w] × H[w]) 2 τ[s] : Type)
local notation "J[" w "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[w] 0)
local notation "G[" s "," w "]" => (zeroTraceTimeGraph (μ := τ[s]) J[w] 0 : Type)
local notation "hT" => ht.trans htT
local notation "L[" s "," hs "," w "," p "]" => cirBochnerPriceCoefficientWeight (T := s) hν hr j w hs
  (cirBoundedPriceCoefficientPath j p)
local notation "A[" s "," hs "," w "]" => L[s,hs,w,ContinuousMap.const (Θ[s]) (BoundedContinuousFunction.const ℝ a)]
local notation "D[" s "," hs "," w "]" => L[s,hs,w,cirGaussianCompensatedDriftPath (T := s) ha hb]
local notation "C[" s "," hs "," w "]" => L[s,hs,w,cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := s) ha hb ν ξ (ν/rate))]
local notation "S[" s "," hs "," w "]" => L[s,hs,w,cirGaussianCompensatedOperatorPriceScorePath (T := s) ha hb j]
local notation "Q[" s "," hs "," w "]" => L[s,hs,w,cirGaussianCompensatedReactionPath (T := s) ha hb]
local notation "σ[" s "," hs "]" => cirStationaryVerticalBochnerTestScore (T := s) hν (rate := rate) j true hs
local notation "light[" s "," hs "," p "]" => cirLightBochnerPriceCoefficient (T := s) hν hr j hs
  (cirBoundedPriceCoefficientPath j p)
local notation "a₀[" s "," hs "]" => light[s,hs,ContinuousMap.const (Θ[s]) (BoundedContinuousFunction.const ℝ a)]
local notation "d₀[" s "," hs "]" => light[s,hs,cirGaussianCompensatedDriftPath (T := s) ha hb]
local notation "c₀[" s "," hs "]" => light[s,hs,cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := s) ha hb ν ξ (ν/rate))]
local notation "l₀[" s "," hs "]" => light[s,hs,cirGaussianCompensatedOperatorPriceScorePath (T := s) ha hb j]
local notation "q₀[" s "," hs "]" => light[s,hs,cirGaussianCompensatedReactionPath (T := s) ha hb]
local notation "E₀[" s "," hs "]" => cirFullLightEvolution hν hr ξ j
  a₀[s,hs] d₀[s,hs] c₀[s,hs] l₀[s,hs] q₀[s,hs]
local notation "K[" s "," hs "]" => cirBochnerTranslatedSpatialForm hν hr ξ j true false
  A[s,hs,true] D[s,hs,true] C[s,hs,true] S[s,hs,true] σ[s,hs] Q[s,hs,true] 0
local notation "E₁[" s "," hs "]" => zeroTraceEvolutionOfClass J[true] K[s,hs]
local notation "R₀[" s "," hs "," f "]" => cirBochnerTranslatedFluxLoad hν hr j false l₀[s,hs] 0 f 0
local notation "R₁[" s "," hs "," f "," u "]" => cirBochnerTranslatedFluxLoad hν hr j true S[s,hs,true] σ[s,hs] f 0+
  cirFullHeavyProjectedBochnerLoad hν hr j A[s,hs,true] D[s,hs,true] C[s,hs,true] S[s,hs,true] σ[s,hs] (u).val.1

/-- The diagonal heavy compensated form is the same on the common initial interval. -/
theorem cirCompensatedGaussianHeavyForm_ae_initialIntervalRestriction : K[T,hT] =ᵐ[τ[t]] K[t,ht] := by
  have hall := cirCompensatedGaussianPhysicalCoefficients_ae_initialIntervalRestriction
    hν hr j true ht htT ha hb ξ
  have hμ : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  have he := ae_mono hμ (cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false
    A[T,hT,true] D[T,hT,true] C[T,hT,true] S[T,hT,true] σ[T,hT] Q[T,hT,true] 0)
  have he₀ := cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false
    A[t,ht,true] D[t,ht,true] C[t,ht,true] S[t,ht,true] σ[t,ht] Q[t,ht,true] 0
  filter_upwards [he,he₀,hall.1,hall.2.1,hall.2.2.1,hall.2.2.2.1,hall.2.2.2.2.1,hall.2.2.2.2.2] with s hFull hShort h₀ h₁ h₂ h₃ h₄ h₅
  simp only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] at hFull hShort
  rw [hFull,hShort,h₀,h₁,h₂,h₃,h₄,h₅]

/-- Matching physical flux sources yield the same compensated light and ranked heavy states on the initial interval. -/
theorem cirCompensatedGaussianPhysicalSolve_initialInterval
    (f₀ : F[T,false]) (g₀ : F[t,false]) (hf₀ : (f₀ : ℝ → H[false] × H[false]) =ᵐ[τ[t]] g₀)
    (f₁ : F[T,true]) (g₁ : F[t,true]) (hf₁ : (f₁ : ℝ → H[true] × H[true]) =ᵐ[τ[t]] g₁)
    (g : G[T,false]) (u : G[t,false]) (h : G[T,true]) (v : G[t,true])
    (hi₀ : Function.Injective E₀[t,ht]) (hi₁ : Function.Injective E₁[t,ht])
    (hg : E₀[T,hT] g = R₀[T,hT,f₀]) (hu : E₀[t,ht] u = R₀[t,ht,g₀])
    (hh : E₁[T,hT] h = R₁[T,hT,f₁,g]) (hv : E₁[t,ht] v = R₁[t,ht,g₁,u]) :
    zeroTraceInitialIntervalRestriction htT J[false] g = u ∧
      zeroTraceInitialIntervalRestriction htT J[true] h = v := by
  have agree := cirCompensatedGaussianPhysicalCoefficients_ae_initialIntervalRestriction
    hν hr j false ht htT ha hb ξ
  simp only [cirBochnerPriceCoefficientWeight_light] at agree
  have hl : zeroTraceInitialIntervalRestriction htT J[false] g = u := by
    refine cirFullLightPhysicalSolve_initialInterval hν hr ξ j htT
      a₀[T,hT] d₀[T,hT] c₀[T,hT] l₀[T,hT] q₀[T,hT]
      a₀[t,ht] d₀[t,ht] c₀[t,ht] l₀[t,ht] q₀[t,ht]
      agree.1 agree.2.1 agree.2.2.1 agree.2.2.2.1 agree.2.2.2.2.2 f₀ g₀ hf₀ g u hi₀ hg hu
  have hw := cirCompensatedGaussianPhysicalCoefficients_ae_initialIntervalRestriction
    hν hr j true ht htT ha hb ξ
  refine ⟨hl,?_⟩
  exact cirHeavyRankedPhysicalSolve_initialInterval hν hr ξ j htT
    A[T,hT,true] D[T,hT,true] C[T,hT,true] S[T,hT,true] σ[T,hT] Q[T,hT,true]
    A[t,ht,true] D[t,ht,true] C[t,ht,true] S[t,ht,true] σ[t,ht] Q[t,ht,true]
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 f₁ g₁ hf₁ g u hl h v
    (cirCompensatedGaussianHeavyForm_ae_initialIntervalRestriction ha hb hν hr ξ j ht htT) hi₁ hh hv

end DufetelleMath.MathematicalFinance
