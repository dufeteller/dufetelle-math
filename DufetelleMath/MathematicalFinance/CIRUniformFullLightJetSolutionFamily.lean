/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianLightCoefficientEnvelope
import DufetelleMath.MathematicalFinance.CIRBochnerScoreTranslation
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import DufetelleMath.MathematicalFinance.CIRUniformFullLightRawPriceJet
import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal

/-! The light price-jet estimate for families of flux data solved by the same diagonal inverses. -/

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

attribute [local instance] cirLightEvolutionDiagonalGroup cirLightEvolutionDiagonalSpace

private noncomputable abbrev lightJetMeasure (ν rate j : ℝ) := cirEnergyMeasure ν rate j false

private noncomputable abbrev lightJetTime (T : ℝ) := volume.restrict (Ioc 0 T)

private abbrev lightJetCoefficient (ν rate j T : ℝ) : Type :=
  ↥(Lp ↥(Lp ℝ ⊤ (lightJetMeasure ν rate j)) ⊤ (lightJetTime T))

private abbrev lightJetPivot (ν rate j : ℝ) : Type :=
  ↥(Lp ℝ 2 (lightJetMeasure ν rate j))

private abbrev lightJetGraph (ν rate j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] : Type :=
  ↥(cirClosedEnergyGraph ν rate (lightJetMeasure ν rate j))

private abbrev lightJetSource (ν rate j T : ℝ) : Type :=
  ↥(Lp (lightJetPivot ν rate j × lightJetPivot ν rate j) 2 (lightJetTime T))

private noncomputable abbrev lightJetMass (ν rate j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] :=
  hilbertPivotMass (cirClosedEnergyGraph_component ν rate (lightJetMeasure ν rate j) 0)

private noncomputable abbrev lightJetTimeGraph (ν rate j T : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] : Type :=
  ↥(zeroTraceTimeGraph (μ := lightJetTime T) (lightJetMass ν rate j) 0)

private abbrev lightJetDual (ν rate j T : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] : Type :=
  ↥(Lp (lightJetGraph ν rate j →L[ℝ] ℝ) 2 (lightJetTime T))

private noncomputable abbrev lightJetEvolution {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : lightJetCoefficient ν rate j T) :
    lightJetTimeGraph ν rate j T →L[ℝ] lightJetDual ν rate j T :=
  cirFullLightEvolution hν hr ξ j a D c L q

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]

local notation "μe" => fun i : ι => lightJetMeasure ν rate (j i)
local notation "τ" => fun i : ι => lightJetTime (T i)
local notation "V" => fun i : ι => lightJetGraph ν rate (j i)
local notation "W" => fun i : ι => lightJetCoefficient ν rate (j i) (T i)
local notation "F" => fun i : ι => lightJetSource ν rate (j i) (T i)
local notation "J" => fun i : ι => lightJetMass ν rate (j i)
local notation "G" => fun i : ι => lightJetTimeGraph ν rate (j i) (T i)
local notation "P" => fun (i : ι) (d : ℝ) => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) false (τ i) d
local notation "S" => fun i : ι => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) false
local notation "A" => fun a D c L q (i : ι) => cirFullTranslatedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)
local notation "R" => fun L f (i : ι) => cirBochnerTranslatedFluxLoad hν hr (j i) false (L i) 0 (f i)

private noncomputable abbrev lightJetEvolutionAtZero {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : lightJetCoefficient ν rate j T) :
    lightJetTimeGraph ν rate j T →L[ℝ] lightJetDual ν rate j T :=
  zeroTraceEvolutionOfClass (lightJetMass ν rate j)
    (cirFullTranslatedBochnerSpatialForm hν hr ξ j a D c L q 0)

private noncomputable abbrev lightJetOrbit {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (g : lightJetTimeGraph ν rate j T) : ℝ → lightJetTimeGraph ν rate j T :=
  fun d => cirZeroTracePriceShift hν hr j false d g

private noncomputable abbrev lightJetSourceOrbit {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (f : lightJetSource ν rate j T) : ℝ → lightJetSource ν rate j T :=
  fun d => cirBochnerPriceShiftFluxPair hν hr j false d f

private noncomputable abbrev lightJetLoad {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (L : lightJetCoefficient ν rate j T) (f : lightJetSource ν rate j T) :
    lightJetDual ν rate j T :=
  cirBochnerTranslatedFluxLoad hν hr j false L 0 f 0

local notation "U" => fun (i : ι) (g : G i) => lightJetOrbit hν hr (j i) g
local notation "Q" => fun (i : ι) (f : F i) => lightJetSourceOrbit hν hr (j i) f
local notation "E" => fun (a D c L q : ∀ i, W i) (i : ι) => lightJetEvolutionAtZero hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)
local notation "E₀" => fun (a D c L q : ∀ i, W i) (i : ι) => lightJetEvolution hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)

/-- Uniform light jet estimates take a source family varying with the center and horizon. -/
theorem exists_uniform_cirFullLightPriceJet_solutionFamily {X : ι → Type*}
    (a D c L q : ∀ i, W i) (n : ℕ) (data : ∀ i, X i → ℝ)
    (f : ∀ i, X i → F i) (g : ∀ i, X i → G i)
    {M Mscore Kloc Kctr B : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ Mscore) (hKloc : 0 ≤ Kloc) (hKctr : 0 ≤ Kctr)
    (hB : 0 ≤ B) (hData : ∀ i x, 0 ≤ data i x)
    (hCoeff : ∀ i b, b ∈ ({a i,D i,c i,L i,q i} : Set (W i)) →
      ContDiff ℝ n (fun d => P i d b) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun d => P i d b) 0‖ ≤ M)
    (hScore : ∀ i k, k ≤ n → ‖iteratedDeriv k (S i) 0‖ ≤ Mscore)
    (hLoc : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) false false‖ ≤ Kloc)
    (hCtr : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) false true‖ ≤ Kctr)
    (hFlux : ∀ i x, ContDiff ℝ n (Q i (f i x)) ∧ ∀ k ≤ n, ‖iteratedDeriv k (Q i (f i x)) 0‖ ≤ data i x)
    (hInv : ∀ i, (E a D c L q i).IsInvertible) (hBound : ∀ (i : ι) (u : G i), ‖u‖ ≤ B*‖E a D c L q i u‖)
    (hEq : ∀ i x, E a D c L q i (g i x) = lightJetLoad hν hr (j i) (L i) (f i x)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ i x,
      ContDiff ℝ n (U i (g i x)) ∧ ∀ k ≤ n, ‖iteratedDeriv k (U i (g i x)) 0‖ ≤ B₁*data i x := by
  let I := Sigma X
  let center (p : I) := j p.1
  let horizon (p : I) := T p.1
  let α (p : I) := a p.1
  let δ (p : I) := D p.1
  let κ (p : I) := c p.1
  let ℓ (p : I) := L p.1
  let r (p : I) := q p.1
  let supply (p : I) := f p.1 p.2
  let state (p : I) := g p.1 p.2
  let loadNorm (p : I) := data p.1 p.2
  have hQuantitative :
      ∃ bound : ℝ, 0 ≤ bound ∧ ∀ k ≤ n, ∀ p : I,
        ‖iteratedDeriv k (U p.1 (state p)) 0‖ ≤ bound*loadNorm p := by
    refine @exists_uniform_cirFullLightRawPriceJet_bounds I ν rate hν hr ξ center horizon
      (fun p => inferInstanceAs (IsLocallyFiniteMeasure (μe p.1))) α δ κ ℓ r supply state n loadNorm
      M Mscore Kloc Kctr B hM hS hKloc hKctr hB (fun p => hData p.1 p.2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun p b hb => (hCoeff p.1 b hb).1
    · exact fun p b hb => (hCoeff p.1 b hb).2
    · exact fun p => hScore p.1
    · exact fun p => hLoc p.1
    · exact fun p => hCtr p.1
    · exact fun p => (hFlux p.1 p.2).1
    · exact fun p => (hFlux p.1 p.2).2
    · exact fun p => hInv p.1
    · exact fun p => hBound p.1
    · exact fun p => hEq p.1 p.2
  obtain ⟨B₁,hB₁,hHigher⟩ := hQuantitative
  refine ⟨B₁,hB₁,fun i x => ⟨?_,fun k hk => hHigher k hk ⟨i,x⟩⟩⟩
  have he : E a D c L q i = E₀ a D c L q i :=
    congrArg (zeroTraceEvolutionOfClass (J i))
      (cirFullTranslatedBochnerSpatialForm_zero hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i))
  have hInv₀ : (E₀ a D c L q i).IsInvertible :=
    Eq.mp (congrArg (fun e => e.IsInvertible) he) (hInv i)
  have heq₀ := (DFunLike.congr_fun he (g i x)).symm.trans (hEq i x)
  exact contDiff_cirFullLightPhysicalEvolutionOrbit hν hr ξ (j i)
    (a i) (D i) (c i) (L i) (q i) (f i x) (g i x) n
    (fun w hw => (hCoeff i w hw).1) (hFlux i x).1 hInv₀ heq₀

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hT : ∀ i, 0 ≤ T i)

local notation "lift[" i "," p "]" => cirLightBochnerPriceCoefficient hν hr (j i) (hT i)
  (cirBoundedPriceCoefficientPath (j i) p)
local notation "α₀" => fun i : ι => lift[i,ContinuousMap.const (Icc (0 : ℝ) (T i)) (BoundedContinuousFunction.const ℝ a)]
local notation "δ₀" => fun i : ι => lift[i,cirGaussianCompensatedDriftPath (T := T i) ha.le hb]
local notation "κ₀" => fun i : ι => lift[i,cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T i) ha.le hb ν ξ (ν/rate))]
local notation "ℓ₀" => fun i : ι => lift[i,cirGaussianCompensatedOperatorPriceScorePath (T := T i) ha.le hb (j i)]
local notation "q₀" => fun i : ι => lift[i,cirGaussianCompensatedReactionPath (T := T i) ha.le hb]
local notation "op" => E₀ α₀ δ₀ κ₀ ℓ₀ q₀

/-- Each light solution for the compensated coefficients inherits a common derivative bound
from a common order-zero inverse bound, simultaneously in the source, center and duration. -/
theorem exists_cirCompensatedGaussianLightPriceJets {X : ι → Type*} (hξ : 0 < ξ)
    (n : ℕ) (data : ∀ i, X i → ℝ) (f : ∀ i, X i → F i) (g : ∀ i, X i → G i)
    {B : ℝ} (hB : 0 ≤ B) (hData : ∀ i x, 0 ≤ data i x)
    (hFlux : ∀ i x, ContDiff ℝ n (Q i (f i x)) ∧ ∀ k ≤ n, ‖iteratedDeriv k (Q i (f i x)) 0‖ ≤ data i x)
    (hInv : ∀ i, (op i).IsInvertible) (hBound : ∀ (i : ι) (u : G i), ‖u‖ ≤ B*‖op i u‖)
    (hEq : ∀ i x, op i (g i x) = lightJetLoad hν hr (j i) (ℓ₀ i) (f i x)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ i x,
      ContDiff ℝ n (U i (g i x)) ∧ ∀ k ≤ n, ‖iteratedDeriv k (U i (g i x)) 0‖ ≤ B₁*data i x := by
  have hCoeff := exists_cirCompensatedGaussianLightCoefficientEnvelope ha hb hν hr ξ hξ n
  have hCorrection := exists_norm_iteratedDeriv_cirBochnerPriceScoreCorrection_zero_le_all_intervals
    (zero_lt_one.trans hν) hr n
  let Kloc := cirLocalFluxCoefficientBudget ν rate
  let Kr := cirRankOneFluxCoefficientBudget ν rate
  have hνpos : 0 < ν := zero_lt_one.trans hν
  have hKloc : 0 ≤ Kloc := by dsimp [Kloc,cirLocalFluxCoefficientBudget,cirHardyMultiplierBudget]; positivity
  have hKr : 0 ≤ Kr := by dsimp [Kr,cirRankOneFluxCoefficientBudget,cirRankOneLiftBudget]; positivity
  have he (i : ι) : E α₀ δ₀ κ₀ ℓ₀ q₀ i = op i :=
    congrArg (zeroTraceEvolutionOfClass (J i))
      (cirFullTranslatedBochnerSpatialForm_zero hν hr ξ (j i) (α₀ i) (δ₀ i) (κ₀ i) (ℓ₀ i) (q₀ i))
  refine @exists_uniform_cirFullLightPriceJet_solutionFamily ι ν rate hν hr ξ j T
    (fun i => inferInstanceAs (IsLocallyFiniteMeasure (μe i)))
    X α₀ δ₀ κ₀ ℓ₀ q₀ n data f g hCoeff.choose hCorrection.choose Kloc (Kloc+Kr) B
    hCoeff.choose_spec.1 hCorrection.choose_spec.1 hKloc (add_nonneg hKloc hKr)
    hB hData ?_ ?_ ?_ ?_ hFlux ?_ ?_ ?_
  · exact fun i => hCoeff.choose_spec.2 (hT i) (j i)
  · exact fun i k hk => hCorrection.choose_spec.2 k hk (j i) false (T i)
  · exact fun i => norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr (j i) false
  · exact fun i => norm_cirLinearizedHorizontalFluxCoefficientMap_uniform_le hν hr (j i) false
  · exact fun i => Eq.mpr (congrArg (fun e => e.IsInvertible) (he i)) (hInv i)
  · exact fun i u => (hBound i u).trans_eq
      (congrArg (fun y : lightJetDual ν rate (j i) (T i) => B*‖y‖) (DFunLike.congr_fun (he i).symm u))
  · exact fun i x => (DFunLike.congr_fun (he i) (g i x)).trans (hEq i x)

end DufetelleMath.MathematicalFinance
