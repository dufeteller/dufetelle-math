/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BilinearJetNorm

/-! Finite real derivatives of indexed curves with a common bound relative to the data. -/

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

/-- Derivatives at zero of orders 0 through n are bounded by a single multiple of the
data size. Differentiability holds on the whole real axis. -/
def HasScaledRealJets (n : ℕ) (d : ι → ℝ) (f : ∀ i, ℝ → X i) : Prop :=
  (∀ i, ContDiff ℝ n (f i)) ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ i k, k ≤ n → ‖iteratedDeriv k (f i) 0‖ ≤ C * d i

abbrev HasUniformRealJets (n : ℕ) (f : ∀ i, ℝ → X i) : Prop :=
  HasScaledRealJets n (fun _ => 1) f

theorem HasScaledRealJets.of_le {f : ∀ i, ℝ → X i} (hf : HasScaledRealJets n d f)
    {m : ℕ} (hm : m ≤ n) : HasScaledRealJets m d f := by
  obtain ⟨C,hC,h⟩ := hf.2
  exact ⟨fun i => (hf.1 i).of_le (by exact_mod_cast hm),C,hC,fun i k hk => h i k (hk.trans hm)⟩

theorem HasScaledRealJets.add {f g : ∀ i, ℝ → X i}
    (hf : HasScaledRealJets n d f) (hg : HasScaledRealJets n d g) :
    HasScaledRealJets n d (fun i t => f i t + g i t) := by
  obtain ⟨A,hA,h⟩ := hf.2
  obtain ⟨B,hB,h'⟩ := hg.2
  refine ⟨fun i => (hf.1 i).add (hg.1 i), A+B,add_nonneg hA hB,?_⟩
  intro i k hk
  have hx : ContDiff ℝ k (f i) := (hf.1 i).of_le (by exact_mod_cast hk)
  have hy : ContDiff ℝ k (g i) := (hg.1 i).of_le (by exact_mod_cast hk)
  change ‖iteratedDeriv k (f i + g i) 0‖ ≤ _
  rw [iteratedDeriv_add hx.contDiffAt hy.contDiffAt,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i k hk) (h' i k hk))

theorem HasScaledRealJets.sub {f g : ∀ i, ℝ → X i}
    (hf : HasScaledRealJets n d f) (hg : HasScaledRealJets n d g) :
    HasScaledRealJets n d (fun i t => f i t - g i t) := by
  obtain ⟨A,hA,h⟩ := hf.2
  obtain ⟨B,hB,h'⟩ := hg.2
  refine ⟨fun i => (hf.1 i).sub (hg.1 i), A+B,add_nonneg hA hB,?_⟩
  intro i k hk
  have hx : ContDiff ℝ k (f i) := (hf.1 i).of_le (by exact_mod_cast hk)
  have hy : ContDiff ℝ k (g i) := (hg.1 i).of_le (by exact_mod_cast hk)
  change ‖iteratedDeriv k (f i - g i) 0‖ ≤ _
  rw [iteratedDeriv_sub hx.contDiffAt hy.contDiffAt,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h i k hk) (h' i k hk))

theorem hasUniformRealJets_const (n : ℕ) (x : ∀ i, X i) {C : ℝ} (hc : 0 ≤ C)
    (hx : ∀ i, ‖x i‖ ≤ C) : HasUniformRealJets n (fun i _ => x i) := by
  refine ⟨fun _ => contDiff_const,C,hc,?_⟩
  intro i k _
  rw [mul_one]
  cases k with
  | zero => simpa only [iteratedDeriv_zero] using hx i
  | succ k => simpa [iteratedDeriv_const] using hc

theorem HasScaledRealJets.reindex {f : ∀ i, ℝ → X i} (hf : HasScaledRealJets n d f)
    {κ : Type*} (p : κ → ι) : HasScaledRealJets n (fun j => d (p j)) (fun j => f (p j)) := by
  obtain ⟨C,hC,h⟩ := hf.2
  exact ⟨fun j => hf.1 (p j),C,hC,fun j => h (p j)⟩

end DufetelleMath.Analysis
