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

/-! Uniform finite derivatives of the physical centered CIR equations. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredUniformPriceJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredUniformPriceJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (heavy : Bool)
  (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) heavy)]

local notation "μe" => fun i : ι => cirEnergyMeasure ν rate (j i) heavy
local notation "τ" => fun i : ι => volume.restrict (Ioc 0 (T i))
local notation "V" => fun i : ι => (cirCenteredGraphSubmodule hν hr (j i) heavy : Type)
local notation "W" => fun i : ι => (Lp (Lp ℝ ⊤ (μe i)) ⊤ (τ i) : Type)
local notation "H" => fun i : ι => (Lp ℝ 2 (μe i) : Type)
local notation "F" => fun i : ι => (Lp (H i × H i) 2 (τ i) : Type)
local notation "J" => fun i : ι => cirCenteredGraphMass hν hr (j i) heavy
local notation "G" => fun i : ι => (zeroTraceTimeGraph (μ := τ i) (J i) 0 : Type)
local notation "P" => fun (i : ι) (d : ℝ) => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) heavy (τ i) d
local notation "S" => fun i : ι => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) heavy
local notation "A" => fun a D c L σ q (i : ι) => cirCenteredTranslatedBochnerForm hν hr ξ (j i) heavy (a i) (D i) (c i) (L i) (σ i) (q i)
local notation "R" => fun L σ f (i : ι) => cirCenteredTranslatedBochnerLoad hν hr (j i) heavy (L i) (σ i) (f i 0)

/-- Center- and duration-uniform estimates of all prescribed price derivatives
of the centered physical solution, under common inverse and coefficient budgets. -/
theorem exists_uniform_cirCenteredPhysicalPriceJet_bounds
    (a D c L σ q : ∀ i, W i) (f : ∀ i, ℕ → F i) (g : ∀ i, G i)
    (n : ℕ) (data : ι → ℝ) {M Mscore Mflux C : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ Mscore) (hP : 0 ≤ Mflux) (hC : 0 ≤ C) (hData : ∀ i, 0 ≤ data i)
    (hCoeff : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,σ i,q i} : Set (W i)), ContDiff ℝ n (fun d => P i d b))
    (hCoeffB : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,σ i,q i} : Set (W i)),
      ∀ k ≤ n, ‖iteratedDeriv k (fun d => P i d b) 0‖ ≤ M)
    (hScore : ∀ i k, k ≤ n → ‖iteratedDeriv k (S i) 0‖ ≤ Mscore)
    (hForm : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) heavy true‖ ≤ Mflux)
    (hFlux : ∀ i k, k < n → cirBochnerFluxHasWeakPriceDerivative (j i) heavy (f i k) (f i (k+1)))
    (hFluxB : ∀ i k, k ≤ n → ‖f i k‖ ≤ data i)
    (hInv : ∀ i, (zeroTraceEvolutionOfClass (J i) (A a D c L σ q i 0)).IsInvertible)
    (hInvB : ∀ i u, ‖u‖ ≤ C*‖zeroTraceEvolutionOfClass (J i) (A a D c L σ q i 0) u‖)
    (hg : ∀ i, zeroTraceEvolutionOfClass (J i) (A a D c L σ q i 0) (g i) = R L σ f i 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k (fun d => cirCenteredZeroTracePriceShift hν hr (j i) heavy d (g i)) 0‖ ≤ K*data i := by
  let U (i : ι) (d : ℝ) := cirCenteredZeroTracePriceShift hν hr (j i) heavy d (g i)
  let H₀ := cirHardyMultiplierBudget ν rate false
  let Aa (k : ℕ) := (2 : ℝ)^k*(Mflux*M*(1+Real.sqrt (rate/ν)*H₀*(M+Mscore))+(ξ^2/2)*(1+H₀*M)+M)
  let Fa (k : ℕ) := (2 : ℝ)^k*(2+(Real.sqrt (rate/ν)+1)*H₀*(M+Mscore))
  have hH₀ : 0 ≤ H₀ := by unfold H₀ cirHardyMultiplierBudget; positivity
  have hWeak (i : ι) := contDiff_cirBochnerFluxPriceOrbit_of_weakDerivativeChain hν hr (j i) heavy (f i) n (hFlux i)
  have hFA (i : ι) : ContDiff ℝ n (R L σ f i) :=
    contDiff_cirCenteredTranslatedBochnerLoad hν hr (j i) heavy (L i) (σ i) (f i 0) n
      (hCoeff i (L i) (by simp)) (hCoeff i (σ i) (by simp)) (hWeak i).1
  have hAA (i : ι) : ContDiff ℝ n (A a D c L σ q i) :=
    contDiff_cirCenteredTranslatedBochnerForm hν hr ξ (j i) heavy (a i) (D i) (c i) (L i) (σ i) (q i) n (hCoeff i)
  have hU (i : ι) : ContDiff ℝ n (U i) :=
    contDiff_cirCenteredPhysicalEvolutionOrbit hν hr ξ (j i) heavy (a i) (D i) (c i) (L i) (σ i) (q i) (f i 0) (g i)
      n (hCoeff i) (hWeak i).1 (hInv i) (hg i)
  have he (i : ι) (d : ℝ) : zeroTraceEvolutionOfClass (J i) (A a D c L σ q i d) (U i d) = R L σ f i d :=
    cirCenteredPhysicalEvolutionOrbit_eq hν hr ξ (j i) heavy (a i) (D i) (c i) (L i) (σ i) (q i) (f i 0) (g i) (hg i) d
  have hab (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (A a D c L σ q i) 0‖ ≤ Aa k := by
    have hCk (b : W i) (hb : b ∈ ({a i,D i,c i,L i,σ i,q i} : Set (W i))) :
        ContDiff ℝ k (fun d => P i d b) := (hCoeff i b hb).of_le (by exact_mod_cast hk)
    refine (norm_iteratedDeriv_cirCenteredTranslatedBochnerForm_le hν hr ξ (j i) heavy (a i) (D i) (c i)
      (L i) (σ i) (q i) k hCk).trans ?_
    exact norm_iteratedDeriv_cirBochnerTranslatedSpatialForm_zero_uniform_le hν hr ξ (j i) heavy true
      (a i) (D i) (c i) (L i) (σ i) (q i) k hCk
      (fun b hb m hm => hCoeffB i b hb m (hm.trans hk)) (fun m hm => hScore i m (hm.trans hk)) (hForm i)
  have hfb (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (R L σ f i) 0‖ ≤ Fa k*data i := by
    have hL : ContDiff ℝ k (fun d => P i d (L i)) := (hCoeff i (L i) (by simp)).of_le (by exact_mod_cast hk)
    have hσ : ContDiff ℝ k (fun d => P i d (σ i)) := (hCoeff i (σ i) (by simp)).of_le (by exact_mod_cast hk)
    have hf : ContDiff ℝ k (fun d => cirBochnerPriceShiftFluxPair hν hr (j i) heavy d (f i 0)) :=
      (hWeak i).1.of_le (by exact_mod_cast hk)
    refine (norm_iteratedDeriv_cirCenteredTranslatedBochnerLoad_le hν hr (j i) heavy (L i) (σ i) (f i 0) k hL hσ hf).trans ?_
    refine norm_iteratedDeriv_cirBochnerTranslatedFluxLoad_zero_uniform_le hν hr (j i) heavy (L i) (σ i) (f i 0) k hL hσ hf
      (fun m hm => ⟨hCoeffB i (L i) (by simp) m (hm.trans hk),hCoeffB i (σ i) (by simp) m (hm.trans hk)⟩)
      (fun m hm => hScore i m (hm.trans hk)) ?_
    intro m hm
    rw [(hWeak i).2 m (hm.trans hk)]
    simpa only [cirBochnerPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using hFluxB i m (hm.trans hk)
  let N (i : ι) : NormedAddCommGroup (V i) := (cirCenteredGraphSubmodule hν hr (j i) heavy).normedAddCommGroup
  let L' (i : ι) : NormedSpace ℝ (V i) := (cirCenteredGraphSubmodule hν hr (j i) heavy).normedSpace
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
