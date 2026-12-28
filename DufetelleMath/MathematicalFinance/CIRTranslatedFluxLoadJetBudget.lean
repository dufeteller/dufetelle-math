/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxLoadDerivativeBudget
import Foundations.Analysis.BochnerPairJet

/-! Uniform derivative estimates for the actual translated CIR load. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d
local notation "Q" => fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d

/-- The derivative budget of the physical translated load is uniform in
price center, with the original normalized flux jet as its data scale. -/
theorem norm_iteratedDeriv_cirBochnerTranslatedFluxLoad_zero_uniform_le (L σ : W) (f : F)
    (n : ℕ) {K Kscore Kflux : ℝ}
    (hL : ContDiff ℝ n (fun d => P d L)) (hσ : ContDiff ℝ n (fun d => P d σ))
    (hf : ContDiff ℝ n (fun d => Q d f))
    (hK : ∀ k ≤ n, ‖iteratedDeriv k (fun d => P d L) 0‖ ≤ K ∧ ‖iteratedDeriv k (fun d => P d σ) 0‖ ≤ K)
    (hs : ∀ k ≤ n, ‖iteratedDeriv k (cirBochnerPriceScoreCorrection (T := T) (lt_trans zero_lt_one hν) hr j heavy) 0‖ ≤ Kscore)
    (hF : ∀ k ≤ n, ‖iteratedDeriv k (fun d => Q d f) 0‖ ≤ Kflux) :
    ‖iteratedDeriv n (cirBochnerTranslatedFluxLoad hν hr j heavy L σ f) 0‖ ≤
      (2 : ℝ)^n*(2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*(K+Kscore))*Kflux := by
  let ℓ := fun d => cirBochnerTranslatedScore hν hr j heavy d false L
  let s := fun d => cirBochnerTranslatedScore hν hr j heavy d true σ
  let b := fun d => bochnerPair (ℓ d) (s d)
  let r := cirBochnerPriceScoreCorrection (T := T) (lt_trans zero_lt_one hν) hr j heavy
  have hr' : ContDiff ℝ n r := contDiff_cirBochnerPriceScoreCorrection _ hr j heavy n
  have hℓ : ContDiff ℝ n ℓ := contDiff_cirBochnerTranslatedScore hν hr j heavy n false L hL
  have hσ' : ContDiff ℝ n s := contDiff_cirBochnerTranslatedScore hν hr j heavy n true σ hσ
  have hB : ContDiff ℝ n b := by
    rw [contDiff_iff_contDiffAt]
    exact fun _ => contDiffAt_bochnerPair hℓ.contDiffAt hσ'.contDiffAt
  have he₀ : ℓ = (fun d => P d L)+r := rfl
  have he₁ : s = fun d => P d σ := by
    funext d
    simp only [s,cirBochnerTranslatedScore,ite_true,add_zero]
  have hs₀ : 0 ≤ Kscore := (norm_nonneg _).trans (hs 0 (Nat.zero_le n))
  have hB' (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k b 0‖ ≤ K+Kscore := by
    have hL₀ : ContDiffAt ℝ k (fun d => P d L) 0 := (hL.of_le (by exact_mod_cast hk)).contDiffAt
    have hr₀ : ContDiffAt ℝ k r 0 := (hr'.of_le (by exact_mod_cast hk)).contDiffAt
    have hℓ₀ : ContDiffAt ℝ k ℓ 0 := (hℓ.of_le (by exact_mod_cast hk)).contDiffAt
    have hσ₀ : ContDiffAt ℝ k s 0 := (hσ'.of_le (by exact_mod_cast hk)).contDiffAt
    change ‖iteratedDeriv k (fun d => bochnerPair (ℓ d) (s d)) 0‖ ≤ _
    rw [iteratedDeriv_bochnerPair_top hℓ₀ hσ₀,he₀,he₁,iteratedDeriv_add hL₀ hr₀]
    refine (norm_bochnerPair_top_le _ _).trans (max_le ?_ ?_)
    · exact (norm_add_le _ _).trans (add_le_add (hK k hk).1 (hs k hk))
    · exact (hK k hk).2.trans (le_add_of_nonneg_right hs₀)
  exact norm_iteratedDeriv_cirBochnerFluxLoadOfClass_uniform_le hν hr j heavy hB hf hB' hF

end DufetelleMath.MathematicalFinance
