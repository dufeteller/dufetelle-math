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
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceOrbitEnvelope
import DufetelleMath.MathematicalFinance.CIRBochnerScoreTranslation
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms

/-! Simultaneous strong light and heavy price derivatives for the stationary initial law. -/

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

private noncomputable abbrev stationaryJetEvolutionAtZero {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : cirPhysicalJetCoefficient ν rate j T false) :
    cirPhysicalJetTimeGraph ν rate j T false →L[ℝ] cirPhysicalJetDual ν rate j T false :=
  zeroTraceEvolutionOfClass (cirPhysicalJetMass ν rate j false)
    (cirFullTranslatedBochnerSpatialForm hν hr ξ j a D c L q 0)

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]
  {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hT : ∀ i, 0 ≤ T i)
  (ρ : ∀ i, C(Icc (0 : ℝ) (T i),BoundedContinuousFunction ℝ ℝ))

local notation "μ[" w "," i "]" => cirEnergyMeasure ν rate (j i) w
local notation "F[" w "," i "]" => cirPhysicalJetSource ν rate (j i) (T i) w
local notation "G[" w "," i "]" => cirPhysicalJetTimeGraph ν rate (j i) (T i) w
local notation "Q[" w "," i "," f "]" => cirPhysicalJetSourceOrbit hν hr (j i) w f
local notation "U[" w "," i "," g "]" => cirPhysicalJetOrbit hν hr (j i) w g
local notation "A[" i "]" => ContinuousMap.const (Icc (0 : ℝ) (T i)) (BoundedContinuousFunction.const ℝ a)
local notation "D[" i "]" => cirStationaryBoundedPriceDriftPath (T := T i) ha.le (zero_le_one.trans hb)
local notation "C[" i "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ (ρ i)
local notation "L[" i "]" => cirStationaryOperatorPriceScorePath (T := T i) (zero_le_one.trans hb) (j i)
local notation "R[" i "]" => (0 : C(Icc (0 : ℝ) (T i),BoundedContinuousFunction ℝ ℝ))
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

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)] in
private theorem stationaryPriceJets_light {X : ι → Type*}
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i t, ContDiff ℝ (n+2 : ℕ) (ρ i t : ℝ → ℝ))
    (hρB : ∀ i k, k ≤ n+2 → ∀ t x, ‖iteratedDeriv k (ρ i t : ℝ → ℝ) x‖ ≤ M)
    (data : ∀ i, X i → ℝ) (f : ∀ i, X i → F[false,i]) (g : ∀ i, X i → G[false,i])
    {B : ℝ} (hB : 0 ≤ B) (hData : ∀ i x, 0 ≤ data i x)
    (hFlux : ∀ i x, ContDiff ℝ n Q[false,i,f i x] ∧ ∀ k ≤ n, ‖iteratedDeriv k Q[false,i,f i x] 0‖ ≤ data i x)
    (hInv : ∀ i, E₀[i].IsInvertible) (hBound : ∀ (i : ι) (u : G[false,i]), ‖u‖ ≤ B*‖E₀[i] u‖)
    (hEq : ∀ i x, E₀[i] (g i x) = R₀[i,f i x]) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ i x,
      ContDiff ℝ n U[false,i,g i x] ∧ ∀ k ≤ n, ‖iteratedDeriv k U[false,i,g i x] 0‖ ≤ B₁*data i x := by
  have coeff := exists_cirStationaryInitialPriceOrbitEnvelope (ξ := ξ) ha.le (zero_le_one.trans hb) hν hr hM n
  have loc := exists_norm_iteratedDeriv_cirBochnerPriceScoreCorrection_zero_le_all_intervals
    (zero_lt_one.trans hν) hr n
  let Kloc := cirLocalFluxCoefficientBudget ν rate
  let Kr := cirRankOneFluxCoefficientBudget ν rate
  have hνpos : 0 < ν := zero_lt_one.trans hν
  have hKloc : 0 ≤ Kloc := by dsimp [Kloc,cirLocalFluxCoefficientBudget,cirHardyMultiplierBudget]; positivity
  have hKr : 0 ≤ Kr := by dsimp [Kr,cirRankOneFluxCoefficientBudget,cirRankOneLiftBudget]; positivity
  let α (i : ι) := light[i,A[i]]
  let δ (i : ι) := light[i,D[i]]
  let κ (i : ι) := light[i,C[i]]
  let ℓ (i : ι) := light[i,L[i]]
  let q (i : ι) := light[i,R[i]]
  have he (i : ι) : stationaryJetEvolutionAtZero hν hr ξ (j i) (α i) (δ i) (κ i) (ℓ i) (q i) = E₀[i] :=
    congrArg (zeroTraceEvolutionOfClass (cirPhysicalJetMass ν rate (j i) false))
      (cirFullTranslatedBochnerSpatialForm_zero hν hr ξ (j i) (α i) (δ i) (κ i) (ℓ i) (q i))
  refine @exists_uniform_cirFullLightPriceJet_solutionFamily ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    X α δ κ ℓ q n data f g coeff.choose loc.choose Kloc (Kloc+Kr) B
    coeff.choose_spec.1 loc.choose_spec.1 hKloc (add_nonneg hKloc hKr)
    hB hData ?_ ?_ ?_ ?_ hFlux ?_ ?_ ?_
  · intro i w hw
    have h := coeff.choose_spec.2 (hT i) (j i) false (ρ i) (hρ i) (hρB i) w
    simp only [cirBochnerPriceCoefficientWeight_light,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    exact h (hw.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inr))))
  · exact fun i k hk => loc.choose_spec.2 k hk (j i) false (T i)
  · exact fun i => norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr (j i) false
  · exact fun i => norm_cirLinearizedHorizontalFluxCoefficientMap_uniform_le hν hr (j i) false
  · exact fun i => Eq.mpr (congrArg (fun e => e.IsInvertible) (he i)) (hInv i)
  · exact fun i u => (hBound i u).trans_eq
      (congrArg (fun y : cirPhysicalJetDual ν rate (j i) (T i) false => B*‖y‖)
        (DFunLike.congr_fun (he i).symm u))
  · exact fun i x => (DFunLike.congr_fun (he i) (g i x)).trans (hEq i x)

private theorem stationaryPriceJets_heavy {X : ι → Type*}
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i t, ContDiff ℝ (n+2 : ℕ) (ρ i t : ℝ → ℝ))
    (hρB : ∀ i k, k ≤ n+2 → ∀ t x, ‖iteratedDeriv k (ρ i t : ℝ → ℝ) x‖ ≤ M)
    (data : ∀ i, X i → ℝ)
    (f : ∀ i, X i → F[true,i]) (g₀ : ∀ i, X i → G[false,i]) (g₁ : ∀ i, X i → G[true,i])
    {B C₀ : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hData : ∀ i x, 0 ≤ data i x)
    (hFlux : ∀ i x, ContDiff ℝ n Q[true,i,f i x] ∧ ∀ k ≤ n, ‖iteratedDeriv k Q[true,i,f i x] 0‖ ≤ data i x)
    (hLight : ∀ i x, ContDiff ℝ (n+1 : ℕ) U[false,i,g₀ i x] ∧
      ∀ k ≤ n+1, ‖iteratedDeriv k U[false,i,g₀ i x] 0‖ ≤ C₀*data i x)
    (hInv : ∀ i, E₁[i].IsInvertible)
    (hBound : ∀ (i : ι) (u : G[true,i]), ‖u‖ ≤ B*‖E₁[i] u‖)
    (hEq : ∀ i x, E₁[i] (g₁ i x) = R₁[i,f i x,g₀ i x]) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ i x, ContDiff ℝ n U[true,i,g₁ i x] ∧
      ∀ k ≤ n, ‖iteratedDeriv k U[true,i,g₁ i x] 0‖ ≤ B₁*data i x := by
  have coeff := exists_cirStationaryInitialPriceOrbitEnvelope (ξ := ξ) ha.le (zero_le_one.trans hb) hν hr hM n
  have loc := exists_norm_iteratedDeriv_cirBochnerPriceScoreCorrection_zero_le_all_intervals
    (zero_lt_one.trans hν) hr n
  let Kloc := cirLocalFluxCoefficientBudget ν rate
  have hνpos : 0 < ν := zero_lt_one.trans hν
  have hKloc : 0 ≤ Kloc := by dsimp [Kloc,cirLocalFluxCoefficientBudget,cirHardyMultiplierBudget]; positivity
  let α (i : ι) := heavy[i,A[i]]
  let δ (i : ι) := heavy[i,D[i]]
  let κ (i : ι) := heavy[i,C[i]]
  let ℓ (i : ι) := heavy[i,L[i]]
  let score (i : ι) := σ[i]
  let q (i : ι) := heavy[i,R[i]]
  refine @exists_uniform_cirRankedHeavyPriceJet_solutionFamily ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[true,i]))
    X α δ κ ℓ score q n data f g₀ g₁ coeff.choose loc.choose Kloc B C₀
    coeff.choose_spec.1 loc.choose_spec.1 hKloc hB hC₀ hData
    ?_ ?_ ?_ hFlux hLight hInv hBound hEq
  · exact fun i => coeff.choose_spec.2 (hT i) (j i) true (ρ i) (hρ i) (hρB i)
  · exact fun i k hk => loc.choose_spec.2 k hk (j i) true (T i)
  · exact fun i => norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr (j i) true

/-- At the stationary initial law, a fixed correlation with bounded price derivatives
gives one estimate for the light derivatives through order n+1 and the heavy ones through order n. -/
theorem exists_cirStationaryInitialPairedPriceJets {X : ι → Type*}
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i t, ContDiff ℝ (n+3 : ℕ) (ρ i t : ℝ → ℝ))
    (hρB : ∀ i k, k ≤ n+3 → ∀ t x, ‖iteratedDeriv k (ρ i t : ℝ → ℝ) x‖ ≤ M)
    (data : ∀ i, X i → ℝ)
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
  have hLight := @stationaryPriceJets_light ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    a b ha hb hT ρ X (n+1) M hM hρ hρB data f₀ g₀ B₀ hB₀ hData hFlux₀ hInv₀ hBound₀ hEq₀
  let C₀ := hLight.choose
  have hC₀ : 0 ≤ C₀ := hLight.choose_spec.1
  have hHigher₀ := hLight.choose_spec.2
  have hn : ((n+2 : ℕ) : ℕ∞ω) ≤ ((n+3 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ (n+2)
  have hHeavy := @stationaryPriceJets_heavy ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[true,i]))
    a b ha hb hT ρ X n M hM (fun i t => (hρ i t).of_le hn)
    (fun i k hk => hρB i k (hk.trans (Nat.le_succ (n+2)))) data f₁ g₀ g₁ B₁ C₀ hB₁ hC₀ hData hFlux₁ hHigher₀ hInv₁ hBound₁ hEq₁
  let C₁ := hHeavy.choose
  have hHigher₁ := hHeavy.choose_spec.2
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left _ _),fun i x =>
    ⟨⟨(hHigher₀ i x).1,?_⟩,⟨(hHigher₁ i x).1,?_⟩⟩⟩
  · exact fun k hk => ((hHigher₀ i x).2 k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hData i x))
  · exact fun k hk => ((hHigher₁ i x).2 k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hData i x))

end DufetelleMath.MathematicalFinance
