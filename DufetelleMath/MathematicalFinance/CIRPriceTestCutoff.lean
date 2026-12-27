/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Smooth compact price tests with uniformly controlled factor cutoffs. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem cirPriceCutoff_bounds {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ i ≤ 2, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C) (y : ℝ) :
    |f y| ≤ C ∧ |deriv f y| ≤ C ∧ |deriv (deriv f) y| ≤ C := by
  have h' (i : ℕ) (hi : i ≤ 2) : |iteratedDeriv i f y| ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using h i hi y
  refine ⟨?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_zero] using h' 0 (by decide)
  · simpa only [iteratedDeriv_one] using h' 1 (by decide)
  · have h₂ := h' (1 + 1) le_rfl
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h₂

private theorem exists_cirFactorCutoff :
    ∃ (ψ : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      (∀ n y, |ψ n y| ≤ C ∧ |deriv (ψ n) y| ≤ C ∧ |deriv (deriv (ψ n)) y| ≤ C) ∧
      (∀ y, ∀ᶠ n in atTop, ψ n y = 1 ∧ deriv (ψ n) y = 0 ∧ deriv (deriv (ψ n)) y = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨C, hC, hbound⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv hb 2
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ha₁ (n : ℕ) : a n ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by simp) |>.trans (by norm_num)
  let ψ (n : ℕ) (y : ℝ) := b (a n * y)
  refine ⟨ψ, C, hC, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hb.comp (contDiff_const.mul contDiff_id),
      b.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ (ha n).ne')⟩
  · intro n
    apply cirPriceCutoff_bounds
    intro i hi y
    have hb' : ContDiff ℝ i (b : ℝ → ℝ) := b.contDiff
    unfold ψ
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_mul hb',
      norm_mul, norm_pow, Real.norm_of_nonneg (ha n).le]
    have hpow := pow_le_one₀ (ha n).le (ha₁ n) (n := i)
    refine (mul_le_of_le_one_left (norm_nonneg _) hpow).trans ?_
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hbound i hi _
  · intro y
    have ht : Tendsto (fun n => a n * y) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).mul_const y
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ b.rIn_pos)] with n hn
    have hc : ContinuousAt (fun r : ℝ => a n * r) y := (continuous_const.mul continuous_id).continuousAt
    have he : ψ n =ᶠ[𝓝 y] fun _ => 1 := (b.eventuallyEq_one_of_mem_ball hn).comp_tendsto hc
    have hd : deriv (ψ n) =ᶠ[𝓝 y] fun _ => 0 :=
      he.deriv.mono fun r hr => hr.trans (deriv_const r _)
    exact ⟨he.eq_of_nhds, hd.eq_of_nhds, hd.deriv_eq.trans (deriv_const _ _)⟩

private theorem cirPriceCutoff_test {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (cφ : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) :
    IsCIRGeneratorTest (fun z => φ z.1 * ψ z.2) := by
  refine ⟨(hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd), ?_⟩
  apply (cφ.prod cψ).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport φ).prod (isClosed_tsupport ψ))
  intro z hz
  have hn : φ z.1 * ψ z.2 ≠ 0 := hz
  exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hn).1, subset_tsupport _ (mul_ne_zero_iff.mp hn).2⟩

private theorem cirPriceCutoff_partials {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (h : IsCIRGeneratorTest (fun z => φ z.1 * ψ z.2)) :
    cirPricePartial (fun z => φ z.1 * ψ z.2) = (fun z => deriv φ z.1 * ψ z.2) ∧
    cirFactorPartial (fun z => φ z.1 * ψ z.2) = (fun z => φ z.1 * deriv ψ z.2) := by
  constructor
  · funext z
    exact (h.price_slice z.1 z.2).unique
      ((hφ.differentiable (by simp) z.1).hasDerivAt.mul_const (ψ z.2))
  · funext z
    exact (h.factor_slice z.1 z.2).unique
      ((hψ.differentiable (by simp) z.2).hasDerivAt.const_mul (φ z.1))

/-- Price tests lift to compact smooth tests on both coordinates. All derivatives used
by the physical generator stay uniformly bounded and eventually agree at each point
with the derivatives of the price test extended constantly in the factor. -/
theorem exists_cirPriceTestCutoff (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
    ∃ (v : ℕ → ℝ × ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ n, IsCIRGeneratorTest (v n)) ∧
      (∀ n z, |v n z| ≤ K ∧ |cirPricePartial (v n) z| ≤ K ∧
        |cirPricePartial (cirPricePartial (v n)) z| ≤ K ∧
        |cirFactorPartial (cirPricePartial (v n)) z| ≤ K ∧
        |cirFactorPartial (v n) z| ≤ K ∧ |cirFactorPartial (cirFactorPartial (v n)) z| ≤ K) ∧
      (∀ z : ℝ × ℝ, ∀ᶠ n in atTop, v n z = φ z.1 ∧ cirPricePartial (v n) z = deriv φ z.1 ∧
        cirPricePartial (cirPricePartial (v n)) z = deriv (deriv φ) z.1 ∧
        cirFactorPartial (cirPricePartial (v n)) z = 0 ∧ cirFactorPartial (v n) z = 0 ∧
        cirFactorPartial (cirFactorPartial (v n)) z = 0) := by
  obtain ⟨ψ, C, hC, hψ, hbound, hflat⟩ := exists_cirFactorCutoff
  obtain ⟨B, hB, hφbound⟩ := cφ.exists_bound_iteratedFDeriv hφ 2
  let v (n : ℕ) (z : ℝ × ℝ) := φ z.1 * ψ n z.2
  have hv (n : ℕ) : IsCIRGeneratorTest (v n) :=
    cirPriceCutoff_test hφ cφ (hψ n).1 (hψ n).2
  have hp (n : ℕ) : cirPricePartial (v n) = fun z => deriv φ z.1 * ψ n z.2 :=
    (cirPriceCutoff_partials hφ (hψ n).1 (hv n)).1
  have hf (n : ℕ) : cirFactorPartial (v n) = fun z => φ z.1 * deriv (ψ n) z.2 :=
    (cirPriceCutoff_partials hφ (hψ n).1 (hv n)).2
  have hpp (n : ℕ) :
      cirPricePartial (cirPricePartial (v n)) = (fun z => deriv (deriv φ) z.1 * ψ n z.2) ∧
      cirFactorPartial (cirPricePartial (v n)) = (fun z => deriv φ z.1 * deriv (ψ n) z.2) := by
    have ht := (hv n).price
    rw [hp n] at ht ⊢
    exact cirPriceCutoff_partials (contDiff_infty_iff_deriv.mp hφ).2 (hψ n).1 ht
  have hff (n : ℕ) : cirFactorPartial (cirFactorPartial (v n)) =
      fun z => φ z.1 * deriv (deriv (ψ n)) z.2 := by
    have ht := (hv n).factor
    rw [hf n] at ht ⊢
    exact (cirPriceCutoff_partials hφ (contDiff_infty_iff_deriv.mp (hψ n).1).2 ht).2
  refine ⟨v, B * C, mul_nonneg hB hC, hv, ?_, ?_⟩
  · intro n z
    rw [(hpp n).1, (hpp n).2, hff n, hp n, hf n]
    obtain ⟨b₀, b₁, b₂⟩ := cirPriceCutoff_bounds hφbound z.1
    obtain ⟨c₀, c₁, c₂⟩ := hbound n z.2
    have hm {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ C) : |a*b| ≤ B*C :=
      (abs_mul a b).le.trans (mul_le_mul ha hb (abs_nonneg b) hB)
    exact ⟨hm b₀ c₀, hm b₁ c₀, hm b₂ c₀, hm b₁ c₁, hm b₀ c₁, hm b₀ c₂⟩
  · intro z
    filter_upwards [hflat z.2] with n hn
    rw [(hpp n).1, (hpp n).2, hff n, hp n, hf n]
    simp only [v, hn.1, hn.2.1, hn.2.2, mul_zero, mul_one, and_self]

end DufetelleMath.MathematicalFinance
