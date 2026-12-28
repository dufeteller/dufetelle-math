/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankFluxOrbit
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import Foundations.Analysis.BilinearJetNorm
import Foundations.Analysis.BochnerPairJet

/-! Uniform price jets for the heavy normalized source from light states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2060000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirRankOrbitBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRankOrbitBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "I" => ContinuousLinearMap.inl ℝ H H


private theorem norm_heavyFluxWeightedMap_comp_le (b : B) (Q : V →L[ℝ] H) :
    ‖(lpTopMultiplier μ₁ 2 b).comp Q‖ ≤ ‖b‖*‖Q‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (lpTopMultiplier_apply_norm_le b) (norm_nonneg _))

/-- The heavy rank current from light states has the same price-center
independent budget as a rank current at a single factor weight. -/
theorem norm_cirHeavyRankFluxCoefficientMap_uniform_le :
    ‖cirHeavyRankFluxCoefficientMap hν hr j‖ ≤ cirRankOneFluxCoefficientBudget ν rate := by
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  let W₀ := cirRankOneLiftBudget ν rate false
  let I₀ := cirRankOneLiftBudget ν rate true
  let K₀ := Real.sqrt (1+1/ν)
  have hW₀ : 0 ≤ W₀ := Real.sqrt_nonneg _
  have hI₀ : 0 ≤ I₀ := Real.sqrt_nonneg _
  have hK₀ : 0 ≤ K₀ := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _
    (show 0 ≤ (1/2)*W₀+(ν/2)*I₀*K₀+(1+ν/2)*W₀*K₀ by positivity) fun b => ?_
  have ha : ‖b.1‖ ≤ ‖b‖ := le_max_left _ _
  have hD : ‖b.2.1‖ ≤ ‖b‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hc : ‖b.2.2‖ ≤ ‖b‖ := (le_max_right _ _).trans (le_max_right _ _)
  let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
  let kₓ := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1
  let Wm := cirRankOneFactorLift hν hr j true false
  let Im := cirRankOneFactorLift hν hr j true true
  let M := lpTopMultiplier μ₁ 2
  let A := (M ((1/2 : ℝ) • b.1)).comp (Wm.comp kₓ)
  let C := (M ((ν/2) • b.2.2)).comp (Im.comp k)
  let D := (M (b.2.1-(ν/2) • b.2.2)).comp (Wm.comp k)
  change ‖A+C+D‖ ≤ _
  obtain ⟨hk,hkₓ⟩ := norm_cirClosedEnergyNormalizedMoments_op_le hν hr j false
  have hW : ‖Wm‖ ≤ W₀ := norm_cirRankOneFactorLift_uniform_le hν hr j true false
  have hI : ‖Im‖ ≤ I₀ := norm_cirRankOneFactorLift_uniform_le hν hr j true true
  have hWx : ‖Wm.comp kₓ‖ ≤ W₀ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul hW hkₓ (norm_nonneg _) hW₀)
  have hIk : ‖Im.comp k‖ ≤ I₀*K₀ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hI hk (norm_nonneg _) hI₀)
  have hWk : ‖Wm.comp k‖ ≤ W₀*K₀ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hW hk (norm_nonneg _) hW₀)
  have hA : ‖A‖ ≤ ((1/2)*‖b‖)*W₀ := by
    refine (norm_heavyFluxWeightedMap_comp_le j _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hWx (norm_nonneg _) (by positivity)
  have hC : ‖C‖ ≤ ((ν/2)*‖b‖)*(I₀*K₀) := by
    refine (norm_heavyFluxWeightedMap_comp_le j _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ν/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hIk (norm_nonneg _) (by positivity)
  have hD₀ : ‖D‖ ≤ ((1+ν/2)*‖b‖)*(W₀*K₀) := by
    refine (norm_heavyFluxWeightedMap_comp_le j _ _).trans ?_
    apply mul_le_mul _ hWk (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ν/2),add_mul,one_mul]
    exact add_le_add hD (mul_le_mul_of_nonneg_left hc (by positivity))
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hA hC) hD₀).trans_eq ?_)
  change _ = ((1/2)*W₀+(ν/2)*I₀*K₀+(1+ν/2)*W₀*K₀)*‖b‖
  ring


/-- The derivative budget of the Bochner rank pair keeps the light state
jet scale and the common heavy coefficient bound. -/
theorem norm_iteratedDeriv_cirBochnerHeavyRankFluxPair_le
    {a D c : ℝ → W} {u : ℝ → U} {n : ℕ} {d K L : ℝ}
    (ha : ContDiff ℝ n a) (hD : ContDiff ℝ n D) (hc : ContDiff ℝ n c) (hu : ContDiff ℝ n u)
    (hK : ∀ k ≤ n, ‖iteratedDeriv k a d‖ ≤ K ∧ ‖iteratedDeriv k D d‖ ≤ K ∧ ‖iteratedDeriv k c d‖ ≤ K)
    (hL : ∀ k ≤ n, ‖iteratedDeriv k u d‖ ≤ L) :
    ‖iteratedDeriv n (fun t => cirBochnerHeavyRankFluxPair hν hr j (a t) (D t) (c t) (u t)) d‖ ≤
      (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*L := by
  let r (t : ℝ) := bochnerPair (a t) (bochnerPair (D t) (c t))
  let M := cirHeavyRankFluxCoefficientMap hν hr j
  let N := bochnerBilinearMixed (μ := τ) (p := 2) M
  let E := cirRankOneFluxCoefficientBudget ν rate
  have hE : 0 ≤ E := (norm_nonneg M).trans (norm_cirHeavyRankFluxCoefficientMap_uniform_le hν hr j)
  have hM : ‖N‖ ≤ E := by
    apply ContinuousLinearMap.opNorm_le_bound _ hE
    intro b
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hE (norm_nonneg b))
    intro v
    exact norm_bochnerBilinearMixed_le M hE
      (fun x y => ((M x).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right
          ((M.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_cirHeavyRankFluxCoefficientMap_uniform_le hν hr j) (norm_nonneg x)))
          (norm_nonneg y))) b v
  have hr₀ : ContDiff ℝ n r := by
    rw [contDiff_iff_contDiffAt]
    exact fun _ => contDiffAt_bochnerPair ha.contDiffAt (contDiffAt_bochnerPair hD.contDiffAt hc.contDiffAt)
  have hr₁ (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k r d‖ ≤ K := by
    have ha' : ContDiffAt ℝ k a d := (ha.of_le (by exact_mod_cast hk)).contDiffAt
    have hD' : ContDiffAt ℝ k D d := (hD.of_le (by exact_mod_cast hk)).contDiffAt
    have hc' : ContDiffAt ℝ k c d := (hc.of_le (by exact_mod_cast hk)).contDiffAt
    change ‖iteratedDeriv k (fun t => bochnerPair (a t) (bochnerPair (D t) (c t))) d‖ ≤ _
    rw [iteratedDeriv_bochnerPair_top ha' (contDiffAt_bochnerPair hD' hc'),iteratedDeriv_bochnerPair_top hD' hc']
    exact (norm_bochnerPair_top_le _ _).trans (max_le (hK k hk).1
      ((norm_bochnerPair_top_le _ _).trans (max_le (hK k hk).2.1 (hK k hk).2.2)))
  let I' := (I).compLpL 2 τ
  have hI : ‖I'‖ ≤ 1 := (I).norm_compLpL_le.trans
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      change max ‖x‖ ‖(0 : H)‖ ≤ 1*‖x‖
      simp only [norm_zero,max_eq_left (norm_nonneg x),one_mul,le_refl])
  let g (t : ℝ) := N (r t) (u t)
  have hg : ContDiffAt ℝ n g d := ((N.contDiff.comp hr₀).clm_apply hu).contDiffAt
  have hDg : ‖iteratedDeriv n g d‖ ≤ (2 : ℝ)^n*E*K*L := by
    rw [mul_comm ((2 : ℝ)^n) E]
    exact norm_iteratedDeriv_bilinear_le_of_jet_budgets N hr₀ hu hM hr₁ hL
  change ‖iteratedDeriv n (I' ∘ g) d‖ ≤ _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [I'.iteratedFDeriv_comp_left hg (show (n : ℕ∞ω) ≤ n from le_rfl)]
  change ‖I' (iteratedFDeriv ℝ n g d (fun _ => 1))‖ ≤ _
  exact ((I'.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hI (norm_nonneg _)).trans_eq (one_mul _))).trans
    (by simpa only [iteratedDeriv_eq_iteratedFDeriv] using hDg)

end DufetelleMath.MathematicalFinance
