/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformZeroTraceEvolutionDerivative
import DufetelleMath.MathematicalFinance.CIRPhysicalEvolutionOrbitEquation
import DufetelleMath.MathematicalFinance.CIRTranslatedSpatialFormJetBudget
import DufetelleMath.MathematicalFinance.CIRTranslatedFluxLoadJetBudget

/-! Uniform finite derivatives of the physical CIR local equations. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalUniformPriceJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalUniformPriceJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (heavy : Bool)
  (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) heavy)]

local notation "μe" => fun i : ι => cirEnergyMeasure ν rate (j i) heavy
local notation "τ" => fun i : ι => volume.restrict (Ioc 0 (T i))
local notation "V" => fun i : ι => (cirClosedEnergyGraph ν rate (μe i) : Type)
local notation "W" => fun i : ι => (Lp (Lp ℝ ⊤ (μe i)) ⊤ (τ i) : Type)
local notation "H" => fun i : ι => (Lp ℝ 2 (μe i) : Type)
local notation "F" => fun i : ι => (Lp (H i × H i) 2 (τ i) : Type)
local notation "J" => fun i : ι => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μe i) 0)
local notation "G" => fun i : ι => (zeroTraceTimeGraph (μ := τ i) (J i) 0 : Type)
local notation "P" => fun (i : ι) (d : ℝ) => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) heavy (τ i) d
local notation "S" => fun i : ι => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) heavy
local notation "A" => fun a D c L σ q (i : ι) => cirBochnerTranslatedSpatialForm hν hr ξ (j i) heavy false (a i) (D i) (c i) (L i) (σ i) (q i)
local notation "R" => fun L σ f (i : ι) => cirBochnerTranslatedFluxLoad hν hr (j i) heavy (L i) (σ i) (f i)

/-- Center- and duration-uniform estimates of all prescribed price derivatives
of the local physical solution, under common inverse and coefficient budgets. -/
theorem exists_uniform_cirLocalPhysicalPriceJet_bounds_of_smooth_flux
    (a D c L σ q : ∀ i, W i) (f : ∀ i, F i) (g : ∀ i, G i)
    (n : ℕ) (data : ι → ℝ) {M Mscore Mflux C : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ Mscore) (hP : 0 ≤ Mflux) (hC : 0 ≤ C) (hData : ∀ i, 0 ≤ data i)
    (hCoeff : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,σ i,q i} : Set (W i)), ContDiff ℝ n (fun d => P i d b))
    (hCoeffB : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,σ i,q i} : Set (W i)),
      ∀ k ≤ n, ‖iteratedDeriv k (fun d => P i d b) 0‖ ≤ M)
    (hScore : ∀ i k, k ≤ n → ‖iteratedDeriv k (S i) 0‖ ≤ Mscore)
    (hForm : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) heavy false‖ ≤ Mflux)
    (hFlux : ∀ i, ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr (j i) heavy d (f i)))
    (hFluxB : ∀ i k, k ≤ n →
      ‖iteratedDeriv k (fun d => cirBochnerPriceShiftFluxPair hν hr (j i) heavy d (f i)) 0‖ ≤ data i)
    (hInv : ∀ i, (zeroTraceEvolutionOfClass (J i) (A a D c L σ q i 0)).IsInvertible)
    (hInvB : ∀ i u, ‖u‖ ≤ C*‖zeroTraceEvolutionOfClass (J i) (A a D c L σ q i 0) u‖)
    (hg : ∀ i, zeroTraceEvolutionOfClass (J i) (A a D c L σ q i 0) (g i) = R L σ f i 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k (fun d => cirZeroTracePriceShift hν hr (j i) heavy d (g i)) 0‖ ≤ K*data i := by
  let U (i : ι) (d : ℝ) := cirZeroTracePriceShift hν hr (j i) heavy d (g i)
  let H₀ := cirHardyMultiplierBudget ν rate false
  let Aa (k : ℕ) := (2 : ℝ)^k*(Mflux*M*(1+Real.sqrt (rate/ν)*H₀*(M+Mscore))+(ξ^2/2)*(1+H₀*M)+M)
  let Fa (k : ℕ) := (2 : ℝ)^k*(2+(Real.sqrt (rate/ν)+1)*H₀*(M+Mscore))
  have hH₀ : 0 ≤ H₀ := by unfold H₀ cirHardyMultiplierBudget; positivity
  have hFA (i : ι) : ContDiff ℝ n (R L σ f i) :=
    contDiff_cirBochnerTranslatedFluxLoad hν hr (j i) heavy (L i) (σ i) (f i) n
      (hCoeff i (L i) (by simp)) (hCoeff i (σ i) (by simp)) (hFlux i)
  have hAA (i : ι) : ContDiff ℝ n (A a D c L σ q i) :=
    contDiff_cirBochnerTranslatedSpatialForm hν hr ξ (j i) heavy false (a i) (D i) (c i) (L i) (σ i) (q i) n (hCoeff i)
  have hU (i : ι) : ContDiff ℝ n (U i) :=
    contDiff_cirLocalPhysicalEvolutionOrbit hν hr ξ (j i) heavy (a i) (D i) (c i) (L i) (σ i) (q i) (f i) (g i)
      n (hCoeff i) (hFlux i) (hInv i) (hg i)
  have he (i : ι) (d : ℝ) : zeroTraceEvolutionOfClass (J i) (A a D c L σ q i d) (U i d) = R L σ f i d :=
    cirLocalPhysicalEvolutionOrbit_eq hν hr ξ (j i) heavy (a i) (D i) (c i) (L i) (σ i) (q i) (f i) (g i) (hg i) d
  have hab (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (A a D c L σ q i) 0‖ ≤ Aa k :=
    norm_iteratedDeriv_cirBochnerTranslatedSpatialForm_zero_uniform_le hν hr ξ (j i) heavy false (a i) (D i) (c i)
      (L i) (σ i) (q i) k (fun b hb => (hCoeff i b hb).of_le (by exact_mod_cast hk))
      (fun b hb m hm => hCoeffB i b hb m (hm.trans hk)) (fun m hm => hScore i m (hm.trans hk)) (hForm i)
  have hfb (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (R L σ f i) 0‖ ≤ Fa k*data i := by
    refine norm_iteratedDeriv_cirBochnerTranslatedFluxLoad_zero_uniform_le hν hr (j i) heavy (L i) (σ i) (f i) k
      ((hCoeff i (L i) (by simp)).of_le (by exact_mod_cast hk))
      ((hCoeff i (σ i) (by simp)).of_le (by exact_mod_cast hk))
      ((hFlux i).of_le (by exact_mod_cast hk))
      (fun m hm => ⟨hCoeffB i (L i) (by simp) m (hm.trans hk),hCoeffB i (σ i) (by simp) m (hm.trans hk)⟩)
      (fun m hm => hScore i m (hm.trans hk)) ?_
    intro m hm
    exact hFluxB i m (hm.trans hk)
  let N (i : ι) : NormedAddCommGroup (V i) := (cirClosedEnergyGraph ν rate (μe i)).normedAddCommGroup
  let L' (i : ι) : NormedSpace ℝ (V i) := (cirClosedEnergyGraph ν rate (μe i)).normedSpace
  have hAa (k : ℕ) : 0 ≤ Aa k := by dsimp only [Aa]; positivity
  have hFa (k : ℕ) : 0 ≤ Fa k := by dsimp only [Fa]; positivity
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k (U i) 0‖ ≤ K*data i
  refine @exists_uniform_zeroTraceEvolutionOfClass_derivative_bounds ι V N L' T J (A a D c L σ q) (R L σ f)
    U n data Aa Fa C hC hAa hFa hData ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hAA
  · exact hFA
  · exact hU
  · exact he
  · exact hInvB
  · exact fun i k _ hk => hab i k hk
  · exact hfb

end DufetelleMath.MathematicalFinance
