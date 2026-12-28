/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! Finite derivative budgets under bounded bilinear operations. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The product rule bounds the derivative of a bounded bilinear operation
by the exact binomial sum of the input derivative norms. -/
theorem norm_iteratedDeriv_bilinear_le (B : X →L[ℝ] Y →L[ℝ] Z)
    {f : ℝ → X} {g : ℝ → Y} {n : ℕ} {d : ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ‖iteratedDeriv n (fun t => B (f t) (g t)) d‖ ≤ ‖B‖ *
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖iteratedDeriv i f d‖*‖iteratedDeriv (n-i) g d‖ := by
  let b := (B : X → Y →L[ℝ] Z) ∘ f
  have hb : ContDiff ℝ n b := B.contDiff.comp hf
  have he (i : ℕ) (hi : i ≤ n) : iteratedDeriv i b d = B (iteratedDeriv i f d) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [B.iteratedFDeriv_comp_left hf.contDiffAt (show (i : ℕ∞ω) ≤ n by exact_mod_cast hi)]
    rfl
  have h := norm_iteratedFDeriv_clm_apply hb hg d (show (n : ℕ∞ω) ≤ n from le_rfl)
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [he i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  calc
    _ ≤ (n.choose i : ℝ)*(‖B‖*‖iteratedDeriv i f d‖)*‖iteratedDeriv (n-i) g d‖ := by
      gcongr
      exact B.le_opNorm _
    _ = _ := by ring

/-- Common finite-jet budgets give a uniform product budget even when
the spaces and the bilinear operation vary with the localization center. -/
theorem norm_iteratedDeriv_bilinear_le_of_jet_budgets (B : X →L[ℝ] Y →L[ℝ] Z)
    {f : ℝ → X} {g : ℝ → Y} {n : ℕ} {d : ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) {L M N : ℝ}
    (hL : ‖B‖ ≤ L) (hM : ∀ i ≤ n, ‖iteratedDeriv i f d‖ ≤ M)
    (hN : ∀ i ≤ n, ‖iteratedDeriv i g d‖ ≤ N) :
    ‖iteratedDeriv n (fun t => B (f t) (g t)) d‖ ≤ L * (2 : ℝ)^n * M * N := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le n))
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ‖B‖ * (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖iteratedDeriv i f d‖*‖iteratedDeriv (n-i) g d‖) :=
      norm_iteratedDeriv_bilinear_le B hf hg
    _ ≤ L * (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*M*N) := by
      refine mul_le_mul hL (Finset.sum_le_sum fun i hi => ?_) (by positivity) ((norm_nonneg B).trans hL)
      have hm := hM i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hn := hN (n-i) (Nat.sub_le n i)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hn (norm_nonneg _)
        (mul_nonneg (by positivity) hM₀)
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,hs]; ring

end DufetelleMath.Analysis
