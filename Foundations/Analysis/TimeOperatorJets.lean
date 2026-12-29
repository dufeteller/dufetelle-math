/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformRealJetProduct
import Foundations.Analysis.LpOrbitParameter

/-! Derivatives of operators acting on square integrable time functions. Only their action on each fixed vector must be measurable. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {ι : Type*} {X Y Z : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  {n : ℕ} {μ : ι → Measure ℝ}

def HasTimeOperatorJets (μ : ι → Measure ℝ) (n : ℕ)
    (A : ∀ i, ℝ → ℝ → X i →L[ℝ] Y i) : Prop :=
  ∃ M : ∀ i, ℝ → Lp (X i) 2 (μ i) →L[ℝ] Lp (Y i) 2 (μ i), HasUniformRealJets n M ∧
    ∀ i h u, M i h u =ᵐ[μ i] fun t => A i h t (u t)

variable {A B : ∀ i, ℝ → ℝ → X i →L[ℝ] Y i}

theorem HasTimeOperatorJets.of_le (h : HasTimeOperatorJets μ n A)
    {m : ℕ} (hm : m ≤ n) : HasTimeOperatorJets μ m A := by
  obtain ⟨M,hM,e⟩ := h
  exact ⟨M,hM.of_le hm,e⟩

theorem HasTimeOperatorJets.congr (h : HasTimeOperatorJets μ n A)
    (he : ∀ i s t x, A i s t x = B i s t x) : HasTimeOperatorJets μ n B := by
  have : A = B := funext fun i => funext fun s => funext fun t => ContinuousLinearMap.ext (he i s t)
  exact this ▸ h

theorem HasTimeOperatorJets.comp {C : ∀ i, ℝ → ℝ → Y i →L[ℝ] Z i}
    (hc : HasTimeOperatorJets μ n C) (ha : HasTimeOperatorJets μ n A) :
    HasTimeOperatorJets μ n (fun i s t => (C i s t).comp (A i s t)) := by
  obtain ⟨M,hM,e⟩ := hc
  obtain ⟨N,hN,f⟩ := ha
  refine ⟨_,HasUniformRealJets.comp hM hN,?_⟩
  intro i s u
  filter_upwards [e i s (N i s u),f i s u] with t he hf
  exact he.trans (congrArg (C i s t) hf)

theorem HasTimeOperatorJets.add (ha : HasTimeOperatorJets μ n A) (hb : HasTimeOperatorJets μ n B) :
    HasTimeOperatorJets μ n (fun i s t => A i s t + B i s t) := by
  obtain ⟨M,hM,e⟩ := ha
  obtain ⟨N,hN,f⟩ := hb
  refine ⟨_,hM.add hN,?_⟩
  intro i s u
  filter_upwards [e i s u,f i s u,Lp.coeFn_add (M i s u) (N i s u)] with t he hf hg
  exact hg.trans (congrArg₂ (· + ·) he hf)

theorem HasTimeOperatorJets.sub (ha : HasTimeOperatorJets μ n A) (hb : HasTimeOperatorJets μ n B) :
    HasTimeOperatorJets μ n (fun i s t => A i s t - B i s t) := by
  obtain ⟨M,hM,e⟩ := ha
  obtain ⟨N,hN,f⟩ := hb
  refine ⟨_,hM.sub hN,?_⟩
  intro i s u
  filter_upwards [e i s u,f i s u,Lp.coeFn_sub (M i s u) (N i s u)] with t he hf hg
  exact hg.trans (congrArg₂ (· - ·) he hf)

theorem hasTimeOperatorJets_const (μ : ι → Measure ℝ) (n : ℕ)
    (A : ∀ i, ℝ → X i →L[ℝ] Y i)
    (ha : ∀ i x, AEStronglyMeasurable (fun t => A i t x) (μ i))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i t, ‖A i t‖ ≤ C) :
    HasTimeOperatorJets μ n (fun i _ => A i) := by
  let M := fun i => lpOrbitFamily (p := 2) (A i) (ha i) C (ae_of_all (μ i) (hb i))
  refine ⟨_,hasUniformRealJets_const n M hc (fun i =>
    norm_lpOrbitFamily_le _ _ hc _),fun i s u => lpOrbitFamily_ae _ _ _ _ _⟩

end DufetelleMath.Analysis
