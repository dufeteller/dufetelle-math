/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRTranslatedBoundedFields
import DufetelleMath.MathematicalFinance.CIRBochnerSpatialFormJetBudget
import Foundations.Analysis.BochnerPairJet
import DufetelleMath.MathematicalFinance.CIRPriceShiftSpatialForm
import DufetelleMath.MathematicalFinance.CIRShiftedFormDerivative

/-! Physical translated CIR forms in the bounded time space. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTranslatedJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTranslatedJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S" => (Lp (V →L[ℝ] V →L[ℝ] ℝ) ⊤ τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d

/-- The derivative budget of the actual translated form depends only on
the common raw coefficient and localization-score jet budgets. -/
theorem norm_iteratedDeriv_cirBochnerTranslatedSpatialForm_zero_uniform_le
    (complete : Bool) (a D c L σ q : W) (n : ℕ) {K Kscore Kflux : ℝ}
    (h : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b))
    (hK : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ∀ k ≤ n, ‖iteratedDeriv k (fun d => P d b) 0‖ ≤ K)
    (hs : ∀ k ≤ n, ‖iteratedDeriv k (cirBochnerPriceScoreCorrection (T := T) (lt_trans zero_lt_one hν) hr j heavy) 0‖ ≤ Kscore)
    (hF : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete‖ ≤ Kflux) :
    let C := cirHardyMultiplierBudget ν rate false
    ‖iteratedDeriv n (cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete a D c L σ q) 0‖ ≤
      (2 : ℝ)^n*(Kflux*K*(1+Real.sqrt (rate/ν)*C*(K+Kscore))+(ξ^2/2)*(1+C*K)+K) := by
  intro C
  let b (d : ℝ) := bochnerPair (P d a) (bochnerPair (P d D) (P d c))
  let ℓ := fun d => cirBochnerTranslatedScore hν hr j heavy d false L
  let s := fun d => cirBochnerTranslatedScore hν hr j heavy d true σ
  let q' := fun d => P d q
  let f := cirBochnerPriceScoreCorrection (T := T) (lt_trans zero_lt_one hν) hr j heavy
  let U := cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete
  have ha := h a (by simp)
  have hD := h D (by simp)
  have hc := h c (by simp)
  have hL := h L (by simp)
  have hσ := h σ (by simp)
  have hq : ContDiff ℝ n q' := h q (by simp)
  have hf : ContDiff ℝ n f := contDiff_cirBochnerPriceScoreCorrection _ hr j heavy n
  have hb : ContDiff ℝ n b := by
    rw [contDiff_iff_contDiffAt]
    exact fun _ => contDiffAt_bochnerPair ha.contDiffAt (contDiffAt_bochnerPair hD.contDiffAt hc.contDiffAt)
  have hℓ : ContDiff ℝ n ℓ := contDiff_cirBochnerTranslatedScore hν hr j heavy n false L hL
  have hh : ContDiff ℝ n s := contDiff_cirBochnerTranslatedScore hν hr j heavy n true σ hσ
  have hb' (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k b 0‖ ≤ K := by
    have ha₀ : ContDiffAt ℝ k (fun d => P d a) 0 := (ha.of_le (by exact_mod_cast hk)).contDiffAt
    have hD₀ : ContDiffAt ℝ k (fun d => P d D) 0 := (hD.of_le (by exact_mod_cast hk)).contDiffAt
    have hc₀ : ContDiffAt ℝ k (fun d => P d c) 0 := (hc.of_le (by exact_mod_cast hk)).contDiffAt
    change ‖iteratedDeriv k (fun d => bochnerPair (P d a) (bochnerPair (P d D) (P d c))) 0‖ ≤ K
    rw [iteratedDeriv_bochnerPair_top ha₀ (contDiffAt_bochnerPair hD₀ hc₀),iteratedDeriv_bochnerPair_top hD₀ hc₀]
    exact (norm_bochnerPair_top_le _ _).trans (max_le (hK a (by simp) k hk)
      ((norm_bochnerPair_top_le _ _).trans (max_le (hK D (by simp) k hk) (hK c (by simp) k hk))))
  have hℓ' (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k ℓ 0‖ ≤ K+Kscore := by
    have hL₀ : ContDiffAt ℝ k (fun d => P d L) 0 := (hL.of_le (by exact_mod_cast hk)).contDiffAt
    have hf₀ : ContDiffAt ℝ k f 0 := (hf.of_le (by exact_mod_cast hk)).contDiffAt
    have he : ℓ = (fun d => P d L)+f := by
      funext d
      exact rfl
    rw [he,iteratedDeriv_add hL₀ hf₀]
    exact (norm_add_le _ _).trans (add_le_add (hK L (by simp) k hk) (hs k hk))
  have hs' (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k s 0‖ ≤ K := by
    have he : s = fun d => P d σ := by
      funext d
      simp only [s,cirBochnerTranslatedScore,ite_true,add_zero]
    rw [he]
    exact hK σ (by simp) k hk
  exact norm_iteratedDeriv_cirBochnerSpatialFormClass_uniform_le hν hr ξ j heavy U hb hℓ hh hq hF
    hb' hℓ' hs' (hK q (by simp))

end

end DufetelleMath.MathematicalFinance
