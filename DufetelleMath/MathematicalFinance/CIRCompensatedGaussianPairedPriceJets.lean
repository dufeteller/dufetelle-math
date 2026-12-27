/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes
import DufetelleMath.MathematicalFinance.CIRUniformFullLightJetSolutionFamily
import DufetelleMath.MathematicalFinance.CIRUniformRankedHeavyJetSolutionFamily

/-! Common light and heavy derivative estimates for compensated Gaussian evolutions. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]
  {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hT : ∀ i, 0 ≤ T i)

local notation "μ[" w "," i "]" => cirEnergyMeasure ν rate (j i) w
local notation "F[" w "," i "]" => cirPhysicalJetSource ν rate (j i) (T i) w
local notation "G[" w "," i "]" => cirPhysicalJetTimeGraph ν rate (j i) (T i) w
local notation "Q[" w "," i "," f "]" => cirPhysicalJetSourceOrbit hν hr (j i) w f
local notation "U[" w "," i "," g "]" => cirPhysicalJetOrbit hν hr (j i) w g
local notation "A[" i "]" => ContinuousMap.const (Icc (0 : ℝ) (T i)) (BoundedContinuousFunction.const ℝ a)
local notation "D[" i "]" => cirGaussianCompensatedDriftPath (T := T i) ha.le hb
local notation "C[" i "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T i) ha.le hb ν ξ (ν/rate))
local notation "L[" i "]" => cirGaussianCompensatedOperatorPriceScorePath (T := T i) ha.le hb (j i)
local notation "R[" i "]" => cirGaussianCompensatedReactionPath (T := T i) ha.le hb
local notation "σ[" i "]" => cirStationaryVerticalBochnerTestScore hν (rate := rate) (j i) true (hT i)
local notation "light[" i "," p "]" => cirLightBochnerPriceCoefficient hν hr (j i) (hT i)
  (cirBoundedPriceCoefficientPath (j i) p)
local notation "heavy[" i "," p "]" => cirBochnerPriceCoefficientWeight hν hr (j i) true (hT i)
  (cirBoundedPriceCoefficientPath (j i) p)
local notation "E₀[" i "]" => cirPhysicalJetLightEvolution hν hr ξ (j i)
  light[i,A[i]] light[i,D[i]] light[i,C[i]] light[i,L[i]] light[i,R[i]]
local notation "E₁[" i "]" => cirPhysicalJetHeavyEvolution hν hr ξ (j i)
  heavy[i,A[i]] heavy[i,D[i]] heavy[i,C[i]] heavy[i,L[i]] σ[i] heavy[i,R[i]]
local notation "R₀[" i "," f "]" => cirPhysicalJetLightLoad hν hr (j i) light[i,L[i]] f
local notation "R₁[" i "," f "," g "]" => cirPhysicalJetHeavyLoad hν hr (j i)
  heavy[i,A[i]] heavy[i,D[i]] heavy[i,C[i]] heavy[i,L[i]] σ[i] f g

/-- Uniform inverse bounds for the two equations yield a common price jet estimate through
order n+1 at the light weight and order n at the heavy weight. -/
theorem exists_cirCompensatedGaussianPairedPriceJets {X : ι → Type*} (hξ : 0 < ξ)
    (n : ℕ) (data : ∀ i, X i → ℝ)
    (f₀ : ∀ i, X i → F[false,i]) (f₁ : ∀ i, X i → F[true,i])
    (g₀ : ∀ i, X i → G[false,i]) (g₁ : ∀ i, X i → G[true,i])
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hData : ∀ i x, 0 ≤ data i x)
    (hFlux₀ : ∀ i x, ContDiff ℝ (n+1 : ℕ) Q[false,i,f₀ i x] ∧
      ∀ k ≤ n+1, ‖iteratedDeriv k Q[false,i,f₀ i x] 0‖ ≤ data i x)
    (hFlux₁ : ∀ i x, ContDiff ℝ n Q[true,i,f₁ i x] ∧
      ∀ k ≤ n, ‖iteratedDeriv k Q[true,i,f₁ i x] 0‖ ≤ data i x)
    (hInv₀ : ∀ i, E₀[i].IsInvertible) (hInv₁ : ∀ i, E₁[i].IsInvertible)
    (hBound₀ : ∀ (i : ι) (u : G[false,i]), ‖u‖ ≤ B₀*‖E₀[i] u‖)
    (hBound₁ : ∀ (i : ι) (u : G[true,i]), ‖u‖ ≤ B₁*‖E₁[i] u‖)
    (hEq₀ : ∀ i x, E₀[i] (g₀ i x) = R₀[i,f₀ i x])
    (hEq₁ : ∀ i x, E₁[i] (g₁ i x) = R₁[i,f₁ i x,g₀ i x]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x,
      (ContDiff ℝ (n+1 : ℕ) U[false,i,g₀ i x] ∧
        ∀ k ≤ n+1, ‖iteratedDeriv k U[false,i,g₀ i x] 0‖ ≤ B*data i x) ∧
      (ContDiff ℝ n U[true,i,g₁ i x] ∧
        ∀ k ≤ n, ‖iteratedDeriv k U[true,i,g₁ i x] 0‖ ≤ B*data i x) := by
  have hLight := @exists_cirCompensatedGaussianLightPriceJets ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    a b ha hb hT X hξ (n+1) data f₀ g₀ B₀ hB₀ hData hFlux₀ hInv₀ hBound₀ hEq₀
  let C₀ := hLight.choose
  have hC₀ : 0 ≤ C₀ := hLight.choose_spec.1
  have hHigher₀ := hLight.choose_spec.2
  have hHeavy := @exists_cirCompensatedGaussianHeavyPriceJets ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[true,i]))
    a b ha hb hT X hξ n data f₁ g₀ g₁ B₁ C₀ hB₁ hC₀ hData hFlux₁ hHigher₀ hInv₁ hBound₁ hEq₁
  let C₁ := hHeavy.choose
  have hHigher₁ := hHeavy.choose_spec.2
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left _ _),fun i x =>
    ⟨⟨(hHigher₀ i x).1,?_⟩,⟨(hHigher₁ i x).1,?_⟩⟩⟩
  · exact fun k hk => ((hHigher₀ i x).2 k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hData i x))
  · exact fun k hk => ((hHigher₁ i x).2 k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hData i x))

end DufetelleMath.MathematicalFinance
