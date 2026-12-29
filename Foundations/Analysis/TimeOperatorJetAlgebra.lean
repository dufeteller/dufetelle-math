/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeOperatorJets

/-! Taking a difference from the value at zero removes a shift independent part with no bound on its norm. -/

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

theorem HasUniformRealJets.freeze {f : ∀ i, ℝ → X i} (h : HasUniformRealJets n f) :
    HasUniformRealJets n (fun i _ => f i 0) := by
  obtain ⟨C,hc,hb⟩ := h.2
  exact hasUniformRealJets_const n (fun i => f i 0) hc fun i => by
    simpa only [iteratedDeriv_zero,mul_one] using hb i 0 (Nat.zero_le n)

theorem HasTimeOperatorJets.freeze {A : ∀ i, ℝ → ℝ → X i →L[ℝ] Y i}
    (h : HasTimeOperatorJets μ n A) :
    HasTimeOperatorJets μ n (fun i _ => A i 0) := by
  obtain ⟨M,hM,e⟩ := h
  exact ⟨_,HasUniformRealJets.freeze hM,fun i _ => e i 0⟩

theorem HasTimeOperatorJets.difference {A B : ∀ i, ℝ → ℝ → X i →L[ℝ] Y i}
    (ha : HasTimeOperatorJets μ n A)
    (he : ∀ i h t x, B i h t x - B i 0 t x = A i h t x - A i 0 t x) :
    HasTimeOperatorJets μ n (fun i h t => B i h t - B i 0 t) :=
  (ha.sub ha.freeze).congr fun i h t x => (he i h t x).symm

theorem hasTimeOperatorJets_static (μ : ι → Measure ℝ) (n : ℕ)
    (A : ∀ i, X i →L[ℝ] Y i) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, ‖A i‖ ≤ C) :
    HasTimeOperatorJets μ n (fun i _ _ => A i) :=
  hasTimeOperatorJets_const μ n (fun i _ => A i)
    (fun _ _ => aestronglyMeasurable_const) hc (fun i _ => hb i)

theorem hasTimeOperatorJets_continuous (μ : ι → Measure ℝ) (n : ℕ)
    (A : ∀ i, ℝ → X i →L[ℝ] Y i)
    (ha : ∀ i x, Continuous (fun t => A i t x))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i t, ‖A i t‖ ≤ C) :
    HasTimeOperatorJets μ n (fun i _ => A i) :=
  hasTimeOperatorJets_const μ n A (fun i x => (ha i x).aestronglyMeasurable) hc hb

theorem HasTimeOperatorJets.smul {A : ∀ i, ℝ → ℝ → X i →L[ℝ] Y i}
    (ha : HasTimeOperatorJets μ n A) (c : ℝ) :
    HasTimeOperatorJets μ n (fun i s t => c • A i s t) := by
  have hb : ∀ i, ‖c • ContinuousLinearMap.id ℝ (Y i)‖ ≤ ‖c‖ := by
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  exact ((hasTimeOperatorJets_static μ n _ (norm_nonneg _) hb).comp ha).congr fun _ _ _ _ => rfl

end DufetelleMath.Analysis
