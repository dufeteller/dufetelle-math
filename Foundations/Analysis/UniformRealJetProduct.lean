/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformRealJets

/-! Uniform product rules in variable operator and data spaces. -/

open Filter
open scoped ContDiff

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.Analysis

variable {ι : Type*} {X Y Z : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  {n : ℕ} {d : ι → ℝ}

theorem HasUniformRealJets.bilinear {f : ∀ i, ℝ → X i} {g : ∀ i, ℝ → Y i}
    (hf : HasUniformRealJets n f) (hg : HasScaledRealJets n d g)
    (b : ∀ i, X i →L[ℝ] Y i →L[ℝ] Z i) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i, ‖b i‖ ≤ L) :
    HasScaledRealJets n d (fun i t => b i (f i t) (g i t)) := by
  obtain ⟨A,hA,h⟩ := hf.2
  obtain ⟨B,hB,h'⟩ := hg.2
  refine ⟨fun i => ((b i).contDiff.comp (hf.1 i)).clm_apply (hg.1 i),
    L * 2^n * A * B,by positivity,?_⟩
  intro i k hk
  have hx : ContDiff ℝ k (f i) := (hf.1 i).of_le (by exact_mod_cast hk)
  have hy : ContDiff ℝ k (g i) := (hg.1 i).of_le (by exact_mod_cast hk)
  have hp : 0 ≤ B * d i := (norm_nonneg _).trans (h' i 0 (Nat.zero_le n))
  have ha (l : ℕ) (hl : l ≤ k) : ‖iteratedDeriv l (f i) 0‖ ≤ A := by
    simpa only [mul_one] using h i l (hl.trans hk)
  refine (norm_iteratedDeriv_bilinear_le_of_jet_budgets (b i) hx hy (hb i) ha
    (fun l hl => h' i l (hl.trans hk))).trans ?_
  rw [mul_assoc (L * 2^n * A)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) hL) hA) hp

theorem HasUniformRealJets.apply {A : ∀ i, ℝ → X i →L[ℝ] Y i} {u : ∀ i, ℝ → X i}
    (ha : HasUniformRealJets n A) (hu : HasScaledRealJets n d u) :
    HasScaledRealJets n d (fun i t => A i t (u i t)) := by
  refine ha.bilinear hu (fun i => ContinuousLinearMap.id ℝ (X i →L[ℝ] Y i)) zero_le_one ?_
  exact fun _ => ContinuousLinearMap.norm_id_le

theorem HasUniformRealJets.comp {A : ∀ i, ℝ → Y i →L[ℝ] Z i}
    {B : ∀ i, ℝ → X i →L[ℝ] Y i} (ha : HasUniformRealJets n A)
    (hb : HasScaledRealJets n d B) :
    HasScaledRealJets n d (fun i t => (A i t).comp (B i t)) := by
  refine ha.bilinear hb (fun i => ContinuousLinearMap.compL ℝ (X i) (Y i) (Z i)) zero_le_one ?_
  exact fun _ => ContinuousLinearMap.norm_compL_le _ _ _ _

end DufetelleMath.Analysis
