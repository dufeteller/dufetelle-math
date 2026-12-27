/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierModalEstimates

/-! Common spectral budgets for damped and undamped Fourier modes. -/

open MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace DufetelleMath.Analysis

/-- A common spectral budget covers both the undamped constant mode and
the damped modes. The trace bound holds at every time. -/
theorem forcedFourierMode_uniform_estimates (rate : ℂ) (f : ℝ → ℂ) {T w K b : ℝ}
    (hT : 0 ≤ T) (hw : 0 ≤ w)
    (hcase : (rate = 0 ∧ w = 1) ∨
      (rate.re < 0 ∧ w / (-rate.re) ≤ K ∧ |rate.im| ≤ b * (-rate.re)))
    (hf : IntervalIntegrable f volume 0 T)
    (hf₂ : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 T) :
    let u := forcedFourierMode rate f
    let F := ∫ s in 0..T, ‖f s‖ ^ 2
    let C := max T K
    w ^ 2 * (∫ s in 0..T, ‖u s‖ ^ 2) ≤ C ^ 2 * F ∧
      (∀ t ∈ Icc 0 T, w * ‖u t‖ ^ 2 ≤ C * F) ∧
      (∫ s in 0..T, ‖rate * u s + f s‖ ^ 2) ≤ (1 + b ^ 2) * F := by
  intro u F C
  have nF : 0 ≤ F := integral_nonneg hT fun _ _ => sq_nonneg _
  rcases hcase with ⟨hr, h1⟩ | ⟨hr,hbound,hskew⟩
  · have eq : u = forcedFourierMode 0 f := congrArg (fun z => forcedFourierMode z f) hr
    obtain ⟨htr,hL⟩ := forcedFourierMode_zero_estimates f hT hf hf₂
    refine ⟨?_,fun t ht => ?_,?_⟩
    · rw [eq,h1,one_pow,one_mul]
      exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT (le_max_left _ _) 2) nF)
    · rw [eq,h1,one_mul]
      exact (htr t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nF)
    · simp only [hr,zero_mul,zero_add]
      exact le_mul_of_one_le_left nF (le_add_of_nonneg_right (sq_nonneg _))
  · have hC : w / (-rate.re) ≤ C := hbound.trans (le_max_right _ _)
    have hpos : 0 ≤ w / (-rate.re) := div_nonneg hw (neg_nonneg.mpr hr.le)
    obtain ⟨hL,_,hD⟩ := forcedFourierMode_weighted_estimates rate f hT hr hw hskew hf hf₂
    refine ⟨hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hC 2) nF),fun t ht => ?_,hD⟩
    have sub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    obtain ⟨_,htr,_⟩ := forcedFourierMode_weighted_estimates rate f ht.1 hr hw hskew
      (hf.mono_set sub) (hf₂.mono_set sub)
    have hmono : (∫ s in 0..t, ‖f s‖ ^ 2) ≤ F :=
      integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => sq_nonneg _) hf₂
    exact htr.trans ((mul_le_mul_of_nonneg_left hmono hpos).trans (mul_le_mul_of_nonneg_right hC nF))

private theorem tsum_weighted_ofReal_le {ι : Type*} (ρ : ι → ℝ≥0∞)
    (F G : ι → ℝ) {k : ℝ} (hk : 0 ≤ k) (h : ∀ i, G i ≤ k * F i) :
    (∑' i, ρ i * ENNReal.ofReal (G i)) ≤
      ENNReal.ofReal k * ∑' i, ρ i * ENNReal.ofReal (F i) := by
  calc
    (∑' i, ρ i * ENNReal.ofReal (G i)) ≤
        ∑' i, ρ i * ENNReal.ofReal (k * F i) :=
      ENNReal.tsum_le_tsum (fun i => by
        gcongr
        exact h i)
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro i
      rw [ENNReal.ofReal_mul hk, mul_left_comm]

/-- Uniform per-mode estimates sum against any nonnegative spectral
weights. The bounds apply to the pointwise trace, the Bochner spatial
norm, and the time derivative of the same modal solution. -/
theorem forcedFourierModes_spectral_estimates {ι : Type*} (ρ : ι → ℝ≥0∞)
    (rate : ι → ℂ) (w : ι → ℝ) (f : ι → ℝ → ℂ) {T K b : ℝ}
    (hT : 0 ≤ T) (hw : ∀ i, 0 ≤ w i)
    (hcase : ∀ i, (rate i = 0 ∧ w i = 1) ∨
      ((rate i).re < 0 ∧ w i / (-(rate i).re) ≤ K ∧ |(rate i).im| ≤ b * (-(rate i).re)))
    (hf : ∀ i, IntervalIntegrable (f i) volume 0 T)
    (hf₂ : ∀ i, IntervalIntegrable (fun s => ‖f i s‖ ^ 2) volume 0 T) :
    let u (i : ι) := forcedFourierMode (rate i) (f i)
    let F (i : ι) := ∫ s in 0..T, ‖f i s‖ ^ 2
    let C := max T K
    let total := ∑' i, ρ i * ENNReal.ofReal (F i)
    (∑' i, ρ i * ENNReal.ofReal (w i ^ 2 * ∫ s in 0..T, ‖u i s‖ ^ 2)) ≤
      ENNReal.ofReal (C ^ 2) * total ∧
    (∀ t ∈ Icc 0 T, (∑' i, ρ i * ENNReal.ofReal (w i * ‖u i t‖ ^ 2)) ≤
      ENNReal.ofReal C * total) ∧
    (∑' i, ρ i * ENNReal.ofReal (∫ s in 0..T, ‖rate i * u i s + f i s‖ ^ 2)) ≤
      ENNReal.ofReal (1 + b ^ 2) * total := by
  intro u F C total
  have B (i : ι) := forcedFourierMode_uniform_estimates (rate i) (f i) hT (hw i) (hcase i) (hf i) (hf₂ i)
  exact ⟨tsum_weighted_ofReal_le ρ F _ (sq_nonneg C) (fun i => (B i).1),
    fun t ht => tsum_weighted_ofReal_le ρ F _ (hT.trans (le_max_left _ _)) (fun i => (B i).2.1 t ht),
    tsum_weighted_ofReal_le ρ F _ (by positivity) (fun i => (B i).2.2)⟩

end DufetelleMath.Analysis
