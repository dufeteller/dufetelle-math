/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFullLightPhysicalPriceJet
import DufetelleMath.MathematicalFinance.CIRFullTranslatedFormJetNorm
import DufetelleMath.MathematicalFinance.CIRTranslatedSpatialFormJetBudget
import DufetelleMath.MathematicalFinance.CIRTranslatedFluxLoadJetBudget

/-! Complete light CIR jet estimates from the physical coefficient and source envelopes. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCompleteLightPhysicalBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCompleteLightPhysicalBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]

local notation "μe" => fun i : ι => cirEnergyMeasure ν rate (j i) false
local notation "τ" => fun i : ι => volume.restrict (Ioc 0 (T i))
local notation "V" => fun i : ι => (cirClosedEnergyGraph ν rate (μe i) : Type)
local notation "W" => fun i : ι => (Lp (Lp ℝ ⊤ (μe i)) ⊤ (τ i) : Type)
local notation "H" => fun i : ι => (Lp ℝ 2 (μe i) : Type)
local notation "F" => fun i : ι => (Lp (H i × H i) 2 (τ i) : Type)
local notation "J" => fun i : ι => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μe i) 0)
local notation "G" => fun i : ι => (zeroTraceTimeGraph (μ := τ i) (J i) 0 : Type)
local notation "P" => fun (i : ι) (d : ℝ) => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) false (τ i) d
local notation "S" => fun i : ι => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) false
local notation "A" => fun a D c L q (i : ι) => cirFullTranslatedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)
local notation "R" => fun L f (i : ι) => cirBochnerTranslatedFluxLoad hν hr (j i) false (L i) 0 (f i)

/-- Ordinary price jet envelopes of the physical coefficients and flux
produce uniform estimates for the entire light solution, including its
factor-constant scalar marginal. -/
theorem exists_uniform_cirFullLightRawPriceJet_bounds
    (a D c L q : ∀ i, W i) (f : ∀ i, F i) (g : ∀ i, G i) (n : ℕ) (data : ι → ℝ)
    {M Mscore Kloc Kctr B : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ Mscore) (hKloc : 0 ≤ Kloc) (hKctr : 0 ≤ Kctr)
    (hB : 0 ≤ B) (hData : ∀ i, 0 ≤ data i)
    (hCoeff : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,q i} : Set (W i)), ContDiff ℝ n (fun d => P i d b))
    (hCoeffB : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,q i} : Set (W i)),
      ∀ k ≤ n, ‖iteratedDeriv k (fun d => P i d b) 0‖ ≤ M)
    (hScore : ∀ i k, k ≤ n → ‖iteratedDeriv k (S i) 0‖ ≤ Mscore)
    (hLoc : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) false false‖ ≤ Kloc)
    (hCtr : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) false true‖ ≤ Kctr)
    (hFlux : ∀ i, ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr (j i) false d (f i)))
    (hFluxB : ∀ i k, k ≤ n → ‖iteratedDeriv k (fun d => cirBochnerPriceShiftFluxPair hν hr (j i) false d (f i)) 0‖ ≤ data i)
    (hInv : ∀ i, (zeroTraceEvolutionOfClass (J i) (A a D c L q i 0)).IsInvertible)
    (hInvB : ∀ i u, ‖u‖ ≤ B*‖zeroTraceEvolutionOfClass (J i) (A a D c L q i 0) u‖)
    (hg : ∀ i, zeroTraceEvolutionOfClass (J i) (A a D c L q i 0) (g i) = R L f i 0) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k (fun d => cirZeroTracePriceShift hν hr (j i) false d (g i)) 0‖ ≤ B₁*data i := by
  let C := cirHardyMultiplierBudget ν rate false
  let J₀ := Real.sqrt (1+ν/(ν-1))
  let form (K : ℝ) (k : ℕ) := (2 : ℝ)^k*(K*M*(1+Real.sqrt (rate/ν)*C*(M+Mscore))+(ξ^2/2)*(1+C*M)+M)
  let formBudget (k : ℕ) := (1+J₀)*form Kctr k+J₀*form Kloc k
  let loadBudget (k : ℕ) := (2 : ℝ)^k*(2+(Real.sqrt (rate/ν)+1)*C*(M+Mscore))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hJ : 0 ≤ J₀ := Real.sqrt_nonneg _
  have hForm (k : ℕ) : 0 ≤ formBudget k := by dsimp only [formBudget,form]; positivity
  have hLoad (k : ℕ) : 0 ≤ loadBudget k := by dsimp only [loadBudget]; positivity
  have hZero (i : ι) : (fun d => P i d (0 : W i)) = fun _ => 0 := funext fun _ => map_zero _
  have hb (i : ι) (k : ℕ) (hk : k ≤ n) :
      ∀ b ∈ ({a i,D i,c i,L i,0,q i} : Set (W i)), ContDiff ℝ k (fun d => P i d b) := by
    intro b hb
    have he : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    by_cases hz : b = 0
    · rw [hz,hZero i]; exact contDiff_const
    · exact (hCoeff i b (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,hz,false_or] using hb)).of_le he
  have hb' (i : ι) (k : ℕ) (hk : k ≤ n) :
      ∀ b ∈ ({a i,D i,c i,L i,0,q i} : Set (W i)), ∀ p ≤ k,
        ‖iteratedDeriv p (fun d => P i d b) 0‖ ≤ M := by
    intro b hb' p hp
    by_cases hz : b = 0
    · rw [hz,hZero i,iteratedDeriv_fun_const_zero,norm_zero]; exact hM
    · exact hCoeffB i b (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,hz,false_or] using hb') p (hp.trans hk)
  have hF (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (A a D c L q i) 0‖ ≤ formBudget k := by
    let A₀ := cirBochnerTranslatedSpatialForm hν hr ξ (j i) false false (a i) (D i) (c i) (L i) 0 (q i)
    let A₁ := cirBochnerTranslatedSpatialForm hν hr ξ (j i) false true (a i) (D i) (c i) (L i) 0 (q i)
    have h₀ : ContDiffAt ℝ k A₀ 0 := (contDiff_cirBochnerTranslatedSpatialForm hν hr ξ (j i) false false
      (a i) (D i) (c i) (L i) 0 (q i) k (hb i k hk)).contDiffAt
    have h₁ : ContDiffAt ℝ k A₁ 0 := (contDiff_cirBochnerTranslatedSpatialForm hν hr ξ (j i) false true
      (a i) (D i) (c i) (L i) 0 (q i) k (hb i k hk)).contDiffAt
    have hM₀ : ‖iteratedDeriv k A₀ 0‖ ≤ form Kloc k :=
      norm_iteratedDeriv_cirBochnerTranslatedSpatialForm_zero_uniform_le hν hr ξ (j i) false false
        (a i) (D i) (c i) (L i) 0 (q i) k (hb i k hk) (hb' i k hk) (fun p hp => hScore i p (hp.trans hk)) (hLoc i)
    have hM₁ : ‖iteratedDeriv k A₁ 0‖ ≤ form Kctr k :=
      norm_iteratedDeriv_cirBochnerTranslatedSpatialForm_zero_uniform_le hν hr ξ (j i) false true
        (a i) (D i) (c i) (L i) 0 (q i) k (hb i k hk) (hb' i k hk) (fun p hp => hScore i p (hp.trans hk)) (hCtr i)
    exact norm_iteratedDeriv_cirFullTranslatedBochnerSpatialForm_le hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)
      h₀ h₁ hM₀ hM₁
  have hR (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (R L f i) 0‖ ≤ loadBudget k*data i := by
    have he : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    exact norm_iteratedDeriv_cirBochnerTranslatedFluxLoad_zero_uniform_le hν hr (j i) false (L i) 0 (f i) k
      (hb i k hk (L i) (by simp)) (hb i k hk 0 (by simp)) ((hFlux i).of_le he)
      (fun p hp => ⟨hb' i k hk (L i) (by simp) p hp,hb' i k hk 0 (by simp) p hp⟩)
      (fun p hp => hScore i p (hp.trans hk)) (fun p hp => hFluxB i p (hp.trans hk))
  exact exists_uniform_cirFullLightPhysicalPriceJet_bounds hν hr ξ j T a D c L q f g n data
    formBudget loadBudget hB hForm hLoad hData hCoeff hFlux hF hR hInv hInvB hg

end DufetelleMath.MathematicalFinance
