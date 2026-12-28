/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyTotalRankedFluxOrbit
import DufetelleMath.MathematicalFinance.CIRUniformLocalPhysicalPriceJet
import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm
import DufetelleMath.MathematicalFinance.CIRProjectedBochnerLoadMap

/-! Uniform heavy derivatives driven by the physical heavy flux and the full light solution. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformRankedHeavyGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformRankedHeavyGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

local notation "μ[" b "," i "]" => cirEnergyMeasure ν rate (j i) b
local notation "τ[" i "]" => volume.restrict (Ioc 0 (T i))
local notation "V[" b "," i "]" => (cirClosedEnergyGraph ν rate μ[b,i] : Type)
local notation "W[" i "]" => (Lp (Lp ℝ ⊤ μ[true,i]) ⊤ τ[i] : Type)
local notation "H[" i "]" => (Lp ℝ 2 μ[true,i] : Type)
local notation "F[" i "]" => (Lp (H[i] × H[i]) 2 τ[i] : Type)
local notation "J[" b "," i "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[b,i] 0)
local notation "G[" b "," i "]" => (zeroTraceTimeGraph (μ := τ[i]) J[b,i] 0 : Type)
local notation "P[" i "]" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) true τ[i] d
local notation "C[" i "]" => ContinuousLinearMap.id ℝ V[false,i]-cirClosedConstantMeanLift hν hr (j i) false
local notation "U[" b "," i "," g "]" => fun d : ℝ => cirZeroTracePriceShift hν hr (j i) b d g
local notation "S[" i "]" => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) true
local notation "K[" i "]" => fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr (j i) true d

/-- The higher heavy energy estimates accept the light solution with a
nonzero factor marginal. Only its centered component contributes to the
heavy rank current, with a uniform multiplier depending on the gamma shape. -/
theorem exists_uniform_cirRankedHeavyPhysicalPriceJet_bounds
    (a D c L σ q : ∀ i, W[i]) (f : ∀ i, F[i]) (g₀ : ∀ i, G[false,i]) (g₁ : ∀ i, G[true,i])
    (n : ℕ) (data light : ι → ℝ) {M Mscore Mflux B : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ Mscore) (hP : 0 ≤ Mflux) (hB : 0 ≤ B)
    (hData : ∀ i, 0 ≤ data i) (hLight : ∀ i, 0 ≤ light i)
    (hCoeff : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,σ i,q i} : Set W[i]), ContDiff ℝ n (fun d => P[i] d b))
    (hCoeffB : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,σ i,q i} : Set W[i]),
      ∀ k ≤ n, ‖iteratedDeriv k (fun d => P[i] d b) 0‖ ≤ M)
    (hScore : ∀ i k, k ≤ n → ‖iteratedDeriv k S[i] 0‖ ≤ Mscore)
    (hForm : ∀ i, ‖cirSelectedHorizontalFluxCoefficientMap hν hr (j i) true false‖ ≤ Mflux)
    (hFlux : ∀ i, ContDiff ℝ n (fun d => K[i] d (f i)))
    (hFluxB : ∀ i k, k ≤ n → ‖iteratedDeriv k (fun d => K[i] d (f i)) 0‖ ≤ data i)
    (hg₀ : ∀ i, ContDiff ℝ n U[false,i,g₀ i])
    (hg₀B : ∀ i k, k ≤ n → ‖iteratedDeriv k U[false,i,g₀ i] 0‖ ≤ light i) :
    let A (i : ι) := cirBochnerTranslatedSpatialForm hν hr ξ (j i) true false
      (a i) (D i) (c i) (L i) (σ i) (q i) 0
    let r (i : ι) := cirBochnerHeavyRankFluxPair hν hr (j i) (a i) (D i) (c i) ((C[i]).compLpL 2 τ[i] (g₀ i).val.1)
    let K₀ := (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*M*(1+Real.sqrt (1+ν/(ν-1)))
    (∀ i, (zeroTraceEvolutionOfClass J[true,i] (A i)).IsInvertible) →
    (∀ i u, ‖u‖ ≤ B*‖zeroTraceEvolutionOfClass J[true,i] (A i) u‖) →
    (∀ i, zeroTraceEvolutionOfClass J[true,i] (A i) (g₁ i) =
      cirBochnerTranslatedFluxLoad hν hr (j i) true (L i) (σ i) (f i+r i) 0) →
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k U[true,i,g₁ i] 0‖ ≤ B₁*(data i+K₀*light i) := by
  intro A r K₀ hInv hInvB hg₁
  have hRank i : ContDiff ℝ n (fun d => K[i] d (r i)) :=
    contDiff_cirBochnerProjectedHeavyRankFluxOrbit hν hr (j i) (a i) (D i) (c i) (g₀ i)
      (hCoeff i (a i) (by simp)) (hCoeff i (D i) (by simp)) (hCoeff i (c i) (by simp)) (hg₀ i)
  have hSum (i : ι) : ContDiff ℝ n (fun d => K[i] d (f i+r i)) := by
    have he : (fun d => K[i] d (f i+r i)) = (fun d => K[i] d (f i))+(fun d => K[i] d (r i)) :=
      funext fun d => map_add (K[i] d) (f i) (r i)
    exact he.symm ▸ (hFlux i).add (hRank i)
  have hR : 0 ≤ cirRankOneFluxCoefficientBudget ν rate := by
    have hνpos : 0 < ν := lt_trans zero_lt_one hν
    unfold cirRankOneFluxCoefficientBudget cirRankOneLiftBudget
    positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  let budget (i : ι) := data i+K₀*light i
  have hBudget (i : ι) : 0 ≤ budget i := add_nonneg (hData i) (mul_nonneg hK₀ (hLight i))
  have hBound (i : ι) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedDeriv k (fun d => K[i] d (f i+r i)) 0‖ ≤ budget i := by
    have he : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    have h₀ : ‖C[i]‖ ≤ 1+Real.sqrt (1+ν/(ν-1)) := norm_cirClosedConstantCenter_light_le hν hr (j i)
    have hb := norm_iteratedDeriv_cirBochnerHeavyTotalRankedFluxOrbit_le hν hr (j i) (a i) (D i) (c i) (g₀ i) (f i)
      ((hCoeff i (a i) (by simp)).of_le he) ((hCoeff i (D i) (by simp)).of_le he)
      ((hCoeff i (c i) (by simp)).of_le he) ((hg₀ i).of_le he) ((hFlux i).of_le he)
      (fun p hp => ⟨hCoeffB i (a i) (by simp) p (hp.trans hk),hCoeffB i (D i) (by simp) p (hp.trans hk),
        hCoeffB i (c i) (by simp) p (hp.trans hk)⟩) (hFluxB i k hk)
      (fun p hp => hg₀B i p (hp.trans hk))
    refine hb.trans (add_le_add le_rfl ?_)
    have hp : (2 : ℝ)^k ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) hk
    calc
      _ ≤ (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*M*((1+Real.sqrt (1+ν/(ν-1)))*light i) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hR) hM)
          (mul_le_mul_of_nonneg_right h₀ (hLight i)) (mul_nonneg (norm_nonneg _) (hLight i)) (by positivity)
      _ = K₀*light i := by dsimp only [K₀]; ring
  exact exists_uniform_cirLocalPhysicalPriceJet_bounds_of_smooth_flux hν hr ξ true j T a D c L σ q
    (fun i => f i+r i) g₁ n budget hM hS hP hB hBudget hCoeff hCoeffB hScore hForm hSum hBound hInv hInvB hg₁

end DufetelleMath.MathematicalFinance
