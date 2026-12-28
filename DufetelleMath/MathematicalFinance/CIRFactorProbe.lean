/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceTestCutoff

/-! Compact tests approximating a function of the factor alone. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Smooth plateaus in log price with both derivatives vanishing uniformly. -/
theorem exists_cirPricePlateaus :
    ∃ (g : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1 ∧ |deriv (g n) x| ≤ C/((n:ℝ)+1) ∧
        |deriv (deriv (g n)) x| ≤ C/((n:ℝ)+1)) ∧
      (∀ x, ∀ᶠ n in atTop, g n x = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨C,hC,hbnd⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv hb 2
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ha₁ (n : ℕ) : a n ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by simp) |>.trans (by norm_num)
  let g (n : ℕ) (x : ℝ) := b (a n * x)
  refine ⟨g,C,hC,fun n => ⟨hb.comp (contDiff_const.mul contDiff_id),
    b.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ (ha n).ne')⟩,?_,?_⟩
  · intro n x
    have hu (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) : |iteratedDeriv i (g n) x| ≤ C/((n:ℝ)+1) := by
      have hbi : ContDiff ℝ i (b : ℝ → ℝ) := b.contDiff
      unfold g
      rw [← Real.norm_eq_abs, iteratedDeriv_comp_const_mul hbi, norm_mul, norm_pow,
        Real.norm_of_nonneg (ha n).le, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hpow : a n ^ i ≤ a n := by simpa using pow_le_pow_of_le_one (ha n).le (ha₁ n) hi
      refine (mul_le_mul hpow (hbnd i hi' _) (norm_nonneg _) (ha n).le).trans ?_
      exact (one_div_mul_eq_div _ _).le
    refine ⟨b.nonneg,b.le_one,?_,?_⟩
    · simpa only [iteratedDeriv_one] using hu 1 le_rfl (by decide)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        hu (1+1) (by decide) le_rfl
  · intro x
    have ht : Tendsto (fun n => a n * x) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).mul_const x
    exact (ht.eventually (Metric.ball_mem_nhds _ b.rIn_pos)).mono fun n hn =>
      (b.eventuallyEq_one_of_mem_ball hn).eq_of_nhds

/-- Product rule for a factor test multiplied by a smooth price cutoff. -/
theorem cirFactorProbe {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    let v := fun z : ℝ × ℝ => g z.1 * f z.2
    IsCIRGeneratorTest v ∧ ∀ (ν rate ξ : ℝ) (A C : ℝ → ℝ) (z : ℝ × ℝ),
      cirPhysicalSpatialGenerator ν rate ξ A C v z =
        (rate/ν * (A z.1/2))*((deriv (deriv g) z.1 - deriv g z.1)*(z.2 * f z.2)) +
        C z.1 * (deriv g z.1 * (z.2 * deriv f z.2)) +
        ξ^2/2*g z.1*((ν-rate*z.2)*deriv f z.2 + z.2*deriv (deriv f) z.2) := by
  intro v
  have hv : IsCIRGeneratorTest v := by
    refine ⟨(hg.comp contDiff_fst).mul (hf.comp contDiff_snd), ?_⟩
    apply (cg.prod cf).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport g).prod (isClosed_tsupport f))
    intro z hz
    have hn : g z.1 * f z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hn).1, subset_tsupport _ (mul_ne_zero_iff.mp hn).2⟩
  refine ⟨hv,fun ν rate ξ A C z => ?_⟩
  have hp : cirPricePartial v = fun z => deriv g z.1 * f z.2 := by
    funext w
    exact (hv.price_slice w.1 w.2).unique
      ((hg.differentiable (by simp) w.1).hasDerivAt.mul_const (f w.2))
  have hy : cirFactorPartial v = fun z => g z.1 * deriv f z.2 := by
    funext w
    exact (hv.factor_slice w.1 w.2).unique
      ((hf.differentiable (by simp) w.2).hasDerivAt.const_mul (g w.1))
  have hdg := ((contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp) z.1).hasDerivAt
  have hdf := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) z.2).hasDerivAt
  have hp' := hv.price.price_slice z.1 z.2
  have hxy := hv.price.factor_slice z.1 z.2
  have hy' := hv.factor.factor_slice z.1 z.2
  rw [hp] at hp' hxy
  rw [hy] at hy'
  unfold cirPhysicalSpatialGenerator
  rw [hp,hy,hp'.unique (hdg.mul_const (f z.2)),hy'.unique (hdf.const_mul (g z.1)),
    hxy.unique ((hf.differentiable (by simp) z.2).hasDerivAt.const_mul (deriv g z.1))]
  ring

end DufetelleMath.MathematicalFinance
