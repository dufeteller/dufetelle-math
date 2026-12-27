/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ExpectedPayoffTaylor
import Foundations.MeasureTheory.ExpectedLinearResponse
import Foundations.Analysis.OrderedIntegralRemainder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Differentiation of expected path payoffs under a weaker shock norm. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MeasureTheory

private theorem abs_linearMap_apply_le_of_local_quadratic
    {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (q : P →L[ℝ] H)
    (F : P → ℝ) (u : P) (D : P →ₗ[ℝ] ℝ) {r C K : ℝ} (hr : 0 < r)
    (hLip : ∀ k, ‖k‖ < r → |F (u+k)-F u| ≤ C*‖q k‖)
    (hError : ∀ k, ‖k‖ < r → |F (u+k)-F u-D k| ≤ K*‖k‖^2) (k : P) :
    |D k| ≤ C*‖q k‖ := by
  let s := fun n : ℕ => 1/((n : ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by dsimp only [s]; positivity
  have hSeq : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hNear : Tendsto (fun n => s n*‖k‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hSeq.mul_const ‖k‖
  have hLim : Tendsto (fun n => C*‖q k‖+s n*(K*‖k‖^2)) atTop (𝓝 (C*‖q k‖)) := by
    simpa only [zero_mul,add_zero] using (hSeq.mul_const (K*‖k‖^2)).const_add (C*‖q k‖)
  refine ge_of_tendsto hLim ?_
  filter_upwards [hNear.eventually_lt_const hr] with n hn
  have hSmall : ‖s n • k‖ < r := by simpa only [norm_smul,Real.norm_of_nonneg (hs n).le] using hn
  let Δ := F (u+s n • k)-F u
  have hTri : |D (s n • k)| ≤ |Δ|+|Δ-D (s n • k)| := by
    simpa only [sub_sub_cancel] using abs_sub Δ (Δ-D (s n • k))
  have h := hTri.trans (add_le_add (hLip _ hSmall) (hError _ hSmall))
  rw [show D (s n • k) = s n*D k from D.map_smul _ _,abs_mul,abs_of_nonneg (hs n).le,
    map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (hs n).le] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (hs n)

/-- An expected smooth path payoff has a bounded derivative for the
weaker shock norm whenever that norm controls the first path increment. -/
theorem exists_expected_path_price_hasFDerivAt
    {Ω P E H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : P) (q : P →L[ℝ] H)
    (X R : P → Ω → E) (hX : ∀ v, AEStronglyMeasurable (X v) μ)
    (hR : ∀ k, AEStronglyMeasurable (R k) μ)
    (hLinear : ∀ k l (c : ℝ), R (k-c • l) =ᵐ[μ] fun ω => R k ω-c • R l ω)
    {A : Ω → ℝ} (hA : MemLp A 2 μ) (hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω)
    {f : E → ℝ} {Df : E → E →L[ℝ] ℝ} (hf : Continuous f) (hDf : Continuous Df)
    {r B L K C₁ C₄ : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hC₁ : 0 ≤ C₁) (hC₄ : 0 ≤ C₄) (hBound : ∀ x, |f x| ≤ B)
    (hDerivBound : ∀ x, ‖Df x‖ ≤ L)
    (hLip : ∀ x z, |f x-f z| ≤ L*‖x-z‖)
    (hTaylor : ∀ x z, |f z-f x-Df x (z-x)| ≤ K*‖z-x‖^2)
    (hBudget : ∀ k, ‖k‖ < r →
      let δ := fun ω => ‖X (u+k) ω-X u ω‖
      MemLp δ 4 μ ∧ (∫ ω,δ ω ∂μ) ≤ C₁*‖q k‖ ∧ Real.sqrt (∫ ω,(δ ω)^4 ∂μ) ≤ C₄*‖k‖^2 ∧
      ∀ᵐ ω ∂μ, ‖X (u+k) ω-X u ω-R k ω‖ ≤ A ω*(‖k‖^2+(δ ω)^2)) :
    let price := fun v => ∫ ω,f (X v ω) ∂μ
    let W := fun ω => K+L*A ω
    ∃ DP : P →L[ℝ] ℝ, HasFDerivAt price DP u ∧
      (∀ k, DP k = ∫ ω,Df (X u ω) (R k ω) ∂μ) ∧
      (∀ k, ‖DP k‖ ≤ (L*C₁)*‖q k‖) ∧
      ∀ k, ‖k‖ < r → |price (u+k)-price u-DP k| ≤
        (Real.sqrt (∫ ω,(W ω)^2 ∂μ)*(1+C₄))*‖k‖^2 := by
  intro price W
  let Hk := fun (k : P) (ω : Ω) => Df (X u ω) (R k ω)
  let C := (Real.sqrt (∫ ω,(W ω)^2 ∂μ)*(1+C₄))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLocal (k : P) (hk : ‖k‖ < r) : Integrable (Hk k) μ ∧
      |price (u+k)-price u-(∫ ω,Hk k ω ∂μ)| ≤ C*‖k‖^2 ∧
      |price (u+k)-price u| ≤ (L*C₁)*‖q k‖ := by
    let δ := fun ω => ‖X (u+k) ω-X u ω‖
    obtain ⟨hδ,hFirst,hFourth,hPath⟩ := hBudget k hk
    have hInt := hδ.integrable (by norm_num)
    have hPow : Integrable (fun ω => (δ ω)^4) μ :=
      (hδ.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ (fun ω => by
        change ‖δ ω‖^4 = (δ ω)^4
        rw [Real.norm_of_nonneg (norm_nonneg _)]))
    obtain ⟨hI,hRem⟩ := abs_expected_payoff_linearization_error_le (hX u) (hX (u+k)) (hR k)
      hA hA₀ hδ.aestronglyMeasurable hPow hf hDf hK hL hBound hDerivBound hTaylor
      (ae_of_all _ (fun _ => le_rfl)) hPath
    refine ⟨hI,hRem.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hFourth)
      (Real.sqrt_nonneg _)).trans_eq (by dsimp only [C]; ring)),?_⟩
    have hfI (v : P) : Integrable (fun ω => f (X v ω)) μ :=
      (integrable_const B).mono' (hf.comp_aestronglyMeasurable (hX v)) (ae_of_all _ (fun ω => hBound (X v ω)))
    change |(∫ ω,f (X (u+k) ω) ∂μ)-(∫ ω,f (X u ω) ∂μ)| ≤ _
    rw [← integral_sub (hfI (u+k)) (hfI u),← Real.norm_eq_abs]
    calc
      _ ≤ ∫ ω,‖f (X (u+k) ω)-f (X u ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω,L*δ ω ∂μ := integral_mono ((hfI (u+k)).sub (hfI u)).norm
        (hInt.const_mul L) (fun ω => hLip _ _)
      _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hFirst hL
  have hLk (k l : P) (c : ℝ) : Hk (k-c • l) =ᵐ[μ] fun ω => Hk k ω-c*Hk l ω := by
    filter_upwards [hLinear k l c] with ω h
    simp only [Hk,h,map_sub,map_smul,smul_eq_mul]
  obtain ⟨D,hDint,hD⟩ := exists_expectedLinearMap_of_local_integrability μ Hk hr hLk
    (fun k hk => (hLocal k hk).1)
  have hRem (k : P) (hk : ‖k‖ < r) : |price (u+k)-price u-D k| ≤ C*‖k‖^2 := by
    rw [hD]
    exact (hLocal k hk).2.1
  have hDL (k : P) : |D k| ≤ (L*C₁)*‖q k‖ :=
    abs_linearMap_apply_le_of_local_quadratic q price u D hr (fun l hl => (hLocal l hl).2.2) hRem k
  let DP := D.mkContinuous (L*C₁*‖q‖) (fun k => by
    rw [Real.norm_eq_abs,mul_assoc]
    exact (hDL k).trans (mul_le_mul_of_nonneg_left (q.le_opNorm k) (mul_nonneg hL hC₁)))
  refine ⟨DP,?_,hD,fun k => by change ‖D k‖ ≤ _; exact hDL k,hRem⟩
  apply Analysis.hasFDerivAt_of_quadratic_remainder price DP u hC
  filter_upwards [Metric.ball_mem_nhds (0 : P) hr] with k hk
  exact hRem k (by simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hk)

end DufetelleMath.MeasureTheory
