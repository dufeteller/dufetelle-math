/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalOrbitEnvelope
import DufetelleMath.MathematicalFinance.CIRBochnerScoreTranslation
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import DufetelleMath.MathematicalFinance.CIRUniformRankedHeavyPhysicalPriceJet
import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveEquations
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Regularity of a physical heavy solution with the rank-one forcing from the light state. -/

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

private noncomputable abbrev heavyJetMeasure (ν rate j : ℝ) (w : Bool) := cirEnergyMeasure ν rate j w

private noncomputable abbrev heavyJetTime (T : ℝ) := volume.restrict (Ioc 0 T)

private abbrev heavyJetCoefficient (ν rate j T : ℝ) : Type :=
  ↥(Lp ↥(Lp ℝ ⊤ (heavyJetMeasure ν rate j true)) ⊤ (heavyJetTime T))

private abbrev heavyJetPivot (ν rate j : ℝ) : Type :=
  ↥(Lp ℝ 2 (heavyJetMeasure ν rate j true))

private abbrev heavyJetGraph (ν rate j : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] : Type :=
  ↥(cirClosedEnergyGraph ν rate (heavyJetMeasure ν rate j w))

private abbrev heavyJetSource (ν rate j T : ℝ) : Type :=
  ↥(Lp (heavyJetPivot ν rate j × heavyJetPivot ν rate j) 2 (heavyJetTime T))

private noncomputable abbrev heavyJetMass (ν rate j : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] :=
  hilbertPivotMass (cirClosedEnergyGraph_component ν rate (heavyJetMeasure ν rate j w) 0)

private noncomputable abbrev heavyJetTimeGraph (ν rate j T : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] : Type :=
  ↥(zeroTraceTimeGraph (μ := heavyJetTime T) (heavyJetMass ν rate j w) 0)

private abbrev heavyJetDual (ν rate j T : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] : Type :=
  ↥(Lp (heavyJetGraph ν rate j true →L[ℝ] ℝ) 2 (heavyJetTime T))

private noncomputable abbrev heavyJetEvolution {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a D c L σ q : heavyJetCoefficient ν rate j T) :
    heavyJetTimeGraph ν rate j T true →L[ℝ] heavyJetDual ν rate j T :=
  zeroTraceEvolutionOfClass (heavyJetMass ν rate j true)
    (cirBochnerTranslatedSpatialForm hν hr ξ j true false a D c L σ q 0)

private noncomputable abbrev heavyJetOrbit {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (w : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)]
    (g : heavyJetTimeGraph ν rate j T w) : ℝ → heavyJetTimeGraph ν rate j T w :=
  fun d => cirZeroTracePriceShift hν hr j w d g

private noncomputable abbrev heavyJetSourceOrbit {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (f : heavyJetSource ν rate j T) : ℝ → heavyJetSource ν rate j T :=
  fun d => cirBochnerPriceShiftFluxPair hν hr j true d f

private noncomputable abbrev heavyJetLoad {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (L σ : heavyJetCoefficient ν rate j T) (f : heavyJetSource ν rate j T) :
    heavyJetDual ν rate j T :=
  cirBochnerTranslatedFluxLoad hν hr j true L σ f 0

private noncomputable abbrev heavyJetPairedLoad {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a D c L σ : heavyJetCoefficient ν rate j T) (f : heavyJetSource ν rate j T)
    (g : heavyJetTimeGraph ν rate j T false) : heavyJetDual ν rate j T :=
  heavyJetLoad hν hr j L σ f + cirFullHeavyProjectedBochnerLoad hν hr j a D c L σ g.val.1

private noncomputable abbrev heavyJetRank {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a D c : heavyJetCoefficient ν rate j T) (g : heavyJetTimeGraph ν rate j T false) :
    heavyJetSource ν rate j T :=
  cirBochnerHeavyRankFluxPair hν hr j a D c
    ((ContinuousLinearMap.id ℝ (heavyJetGraph ν rate j false)-cirClosedConstantMeanLift hν hr j false).compLpL
      2 (heavyJetTime T) g.val.1)

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "W" => heavyJetCoefficient ν rate j T
local notation "F" => heavyJetSource ν rate j T
local notation "G[" w "]" => heavyJetTimeGraph ν rate j T w
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true (heavyJetTime T) d
local notation "E" => heavyJetEvolution hν hr ξ j
local notation "Q" => heavyJetSourceOrbit hν hr j
local notation "U" => heavyJetOrbit hν hr j

private theorem heavyJetRegularity (a D c L σ q : W) (f : F) (g₀ : G[false]) (g₁ : G[true]) (n : ℕ)
    (hCoeff : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b))
    (hFlux : ContDiff ℝ n (Q f)) (hLight : ContDiff ℝ n (U false g₀))
    (hInv : (E a D c L σ q).IsInvertible)
    (hEq : E a D c L σ q g₁ = heavyJetPairedLoad hν hr j a D c L σ f g₀) :
    ContDiff ℝ n (U true g₁) := by
  let r := heavyJetRank hν hr j a D c g₀
  have hRank : ContDiff ℝ n (Q r) :=
    contDiff_cirBochnerProjectedHeavyRankFluxOrbit hν hr j a D c g₀
      (hCoeff a (by simp)) (hCoeff D (by simp)) (hCoeff c (by simp)) hLight
  have hSum : ContDiff ℝ n (Q (f+r)) := by
    have he : Q (f+r) = Q f + Q r := funext fun d => map_add (cirBochnerPriceShiftFluxPair hν hr j true d) f r
    exact he.symm ▸ hFlux.add hRank
  refine contDiff_cirLocalPhysicalEvolutionOrbit hν hr ξ j true a D c L σ q (f+r) g₁ n hCoeff hSum hInv ?_
  exact hEq.trans (cirFullHeavyProjectedBochnerLoad_add_raw hν hr j a D c L σ f g₀.val.1)

end

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

local notation "μ[" w "," i "]" => cirEnergyMeasure ν rate (j i) w
local notation "τ" => fun i : ι => heavyJetTime (T i)
local notation "W" => fun i : ι => heavyJetCoefficient ν rate (j i) (T i)
local notation "F" => fun i : ι => heavyJetSource ν rate (j i) (T i)
local notation "G[" w "," i "]" => heavyJetTimeGraph ν rate (j i) (T i) w
local notation "P" => fun (i : ι) (d : ℝ) => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) true (τ i) d
local notation "S" => fun i : ι => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) true
local notation "E" => fun (a D c L σ q : ∀ i, W i) (i : ι) =>
  heavyJetEvolution hν hr ξ (j i) (a i) (D i) (c i) (L i) (σ i) (q i)
local notation "Q" => fun (i : ι) (f : F i) => heavyJetSourceOrbit hν hr (j i) f
local notation "U[" w "," i "," g "]" => heavyJetOrbit hν hr (j i) w g

/-- Uniform light bounds and the additive rank-one equation give all the prescribed
heavy derivatives, with a bound common to every source, center and duration. -/
theorem exists_uniform_cirRankedHeavyPriceJet_solutionFamily {X : ι → Type*}
    (a D c L σ q : ∀ i, W i) (n : ℕ) (data : ∀ i, X i → ℝ)
    (f : ∀ i, X i → F i) (g₀ : ∀ i, X i → G[false,i]) (g₁ : ∀ i, X i → G[true,i])
    {M Mscore Kloc B C₀ : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ Mscore) (hKloc : 0 ≤ Kloc) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hData : ∀ i x, 0 ≤ data i x)
    (hCoeff : ∀ i b, b ∈ ({a i,D i,c i,L i,σ i,q i} : Set (W i)) →
      ContDiff ℝ n (fun d => P i d b) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun d => P i d b) 0‖ ≤ M)
    (hScore : ∀ i k, k ≤ n → ‖iteratedDeriv k (S i) 0‖ ≤ Mscore)
    (hLoc : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) true false‖ ≤ Kloc)
    (hFlux : ∀ i x, ContDiff ℝ n (Q i (f i x)) ∧ ∀ k ≤ n, ‖iteratedDeriv k (Q i (f i x)) 0‖ ≤ data i x)
    (hLight : ∀ i x, ContDiff ℝ (n+1 : ℕ) U[false,i,g₀ i x] ∧
      ∀ k ≤ n+1, ‖iteratedDeriv k U[false,i,g₀ i x] 0‖ ≤ C₀*data i x)
    (hInv : ∀ i, (E a D c L σ q i).IsInvertible)
    (hBound : ∀ (i : ι) (u : G[true,i]), ‖u‖ ≤ B*‖E a D c L σ q i u‖)
    (hEq : ∀ i x, E a D c L σ q i (g₁ i x) =
      heavyJetPairedLoad hν hr (j i) (a i) (D i) (c i) (L i) (σ i) (f i x) (g₀ i x)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ i x, ContDiff ℝ n U[true,i,g₁ i x] ∧
      ∀ k ≤ n, ‖iteratedDeriv k U[true,i,g₁ i x] 0‖ ≤ B₁*data i x := by
  let I := Sigma X
  let center (p : I) := j p.1
  let horizon (p : I) := T p.1
  let α (p : I) := a p.1
  let δ (p : I) := D p.1
  let κ (p : I) := c p.1
  let ℓ (p : I) := L p.1
  let score (p : I) := σ p.1
  let r (p : I) := q p.1
  let supply (p : I) := f p.1 p.2
  let light (p : I) := g₀ p.1 p.2
  let heavy (p : I) := g₁ p.1 p.2
  let loadNorm (p : I) := data p.1 p.2
  let K := (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*M*(1+Real.sqrt (1+ν/(ν-1)))
  have hn : (n : ℕ∞ω) ≤ ((n+1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ n
  have hQuantitative :
      ∃ bound : ℝ, 0 ≤ bound ∧ ∀ k ≤ n, ∀ p : I,
        ‖iteratedDeriv k U[true,p.1,heavy p] 0‖ ≤ bound*(loadNorm p+K*(C₀*loadNorm p)) := by
    refine @exists_uniform_cirRankedHeavyPhysicalPriceJet_bounds I ν rate hν hr ξ center horizon
      (fun p => inferInstanceAs (IsLocallyFiniteMeasure μ[false,p.1]))
      (fun p => inferInstanceAs (IsLocallyFiniteMeasure μ[true,p.1]))
      α δ κ ℓ score r supply light heavy n loadNorm (fun p => C₀*loadNorm p)
      M Mscore Kloc B hM hS hKloc hB (fun p => hData p.1 p.2)
      (fun p => mul_nonneg hC₀ (hData p.1 p.2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun p b hb => (hCoeff p.1 b hb).1
    · exact fun p b hb => (hCoeff p.1 b hb).2
    · exact fun p => hScore p.1
    · exact fun p => hLoc p.1
    · exact fun p => (hFlux p.1 p.2).1
    · exact fun p => (hFlux p.1 p.2).2
    · exact fun p => (hLight p.1 p.2).1.of_le hn
    · exact fun p k hk => (hLight p.1 p.2).2 k (hk.trans (Nat.le_succ n))
    · exact fun p => hInv p.1
    · exact fun p => hBound p.1
    · intro p
      exact (hEq p.1 p.2).trans (cirFullHeavyProjectedBochnerLoad_add_raw hν hr (center p)
        (α p) (δ p) (κ p) (ℓ p) (score p) (supply p) (light p).val.1)
  obtain ⟨B₁,hB₁,hHigher⟩ := hQuantitative
  have hR : 0 ≤ cirRankOneFluxCoefficientBudget ν rate := by
    have hνpos : 0 < ν := lt_trans zero_lt_one hν
    unfold cirRankOneFluxCoefficientBudget cirRankOneLiftBudget
    positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨B₁*(1+K*C₀),mul_nonneg hB₁ (add_nonneg zero_le_one (mul_nonneg hK hC₀)),fun i x => ⟨?_,?_⟩⟩
  · exact heavyJetRegularity hν hr ξ (j i) (a i) (D i) (c i) (L i) (σ i) (q i) (f i x) (g₀ i x)
      (g₁ i x) n (fun b hb => (hCoeff i b hb).1) (hFlux i x).1 ((hLight i x).1.of_le hn) (hInv i) (hEq i x)
  · intro k hk
    refine (hHigher k hk ⟨i,x⟩).trans_eq ?_
    change B₁*(data i x+K*(C₀*data i x)) = B₁*(1+K*C₀)*data i x
    ring

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hT : ∀ i, 0 ≤ T i)

local notation "lift[" i "," p "]" => cirBochnerPriceCoefficientWeight hν hr (j i) true (hT i)
  (cirBoundedPriceCoefficientPath (j i) p)
local notation "α₁" => fun i : ι => lift[i,ContinuousMap.const (Icc (0 : ℝ) (T i)) (BoundedContinuousFunction.const ℝ a)]
local notation "δ₁" => fun i : ι => lift[i,cirGaussianCompensatedDriftPath (T := T i) ha.le hb]
local notation "κ₁" => fun i : ι => lift[i,cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T i) ha.le hb ν ξ (ν/rate))]
local notation "ℓ₁" => fun i : ι => lift[i,cirGaussianCompensatedOperatorPriceScorePath (T := T i) ha.le hb (j i)]
local notation "q₁" => fun i : ι => lift[i,cirGaussianCompensatedReactionPath (T := T i) ha.le hb]
local notation "σ₁" => fun i : ι => cirStationaryVerticalBochnerTestScore hν (rate := rate) (j i) true (hT i)
local notation "op" => E α₁ δ₁ κ₁ ℓ₁ σ₁ q₁

/-- The compensated physical heavy equation with the light rank-one correction
inherits a common derivative bound for all sources, centers and durations. -/
theorem exists_cirCompensatedGaussianHeavyPriceJets {X : ι → Type*} (hξ : 0 < ξ)
    (n : ℕ) (data : ∀ i, X i → ℝ)
    (f : ∀ i, X i → F i) (g₀ : ∀ i, X i → G[false,i]) (g₁ : ∀ i, X i → G[true,i])
    {B C₀ : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hData : ∀ i x, 0 ≤ data i x)
    (hFlux : ∀ i x, ContDiff ℝ n (Q i (f i x)) ∧ ∀ k ≤ n, ‖iteratedDeriv k (Q i (f i x)) 0‖ ≤ data i x)
    (hLight : ∀ i x, ContDiff ℝ (n+1 : ℕ) U[false,i,g₀ i x] ∧
      ∀ k ≤ n+1, ‖iteratedDeriv k U[false,i,g₀ i x] 0‖ ≤ C₀*data i x)
    (hInv : ∀ i, (op i).IsInvertible)
    (hBound : ∀ (i : ι) (u : G[true,i]), ‖u‖ ≤ B*‖op i u‖)
    (hEq : ∀ i x, op i (g₁ i x) =
      heavyJetPairedLoad hν hr (j i) (α₁ i) (δ₁ i) (κ₁ i) (ℓ₁ i) (σ₁ i) (f i x) (g₀ i x)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ i x, ContDiff ℝ n U[true,i,g₁ i x] ∧
      ∀ k ≤ n, ‖iteratedDeriv k U[true,i,g₁ i x] 0‖ ≤ B₁*data i x := by
  have coeff := exists_cirCompensatedGaussianPhysicalOrbitEnvelope ha hb hν hr hξ n
  let M := coeff.choose
  have hM : 0 ≤ M := coeff.choose_spec.1
  have loc := exists_norm_iteratedDeriv_cirBochnerPriceScoreCorrection_zero_le_all_intervals
    (zero_lt_one.trans hν) hr n
  let Mscore := loc.choose
  have hS : 0 ≤ Mscore := loc.choose_spec.1
  have hScore := loc.choose_spec.2
  let Kloc := cirLocalFluxCoefficientBudget ν rate
  have hνpos : 0 < ν := zero_lt_one.trans hν
  have hKloc : 0 ≤ Kloc := by dsimp [Kloc,cirLocalFluxCoefficientBudget,cirHardyMultiplierBudget]; positivity
  refine @exists_uniform_cirRankedHeavyPriceJet_solutionFamily ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[false,i]))
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure μ[true,i]))
    X α₁ δ₁ κ₁ ℓ₁ σ₁ q₁ n data f g₀ g₁ M Mscore Kloc B C₀ hM hS hKloc hB hC₀ hData
    ?_ ?_ ?_ hFlux hLight hInv hBound hEq
  · exact fun i => coeff.choose_spec.2 (hT i) (j i) true
  · exact fun i k hk => hScore k hk (j i) true (T i)
  · exact fun i => norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr (j i) true

end DufetelleMath.MathematicalFinance
