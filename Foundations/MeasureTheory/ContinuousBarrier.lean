/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.GridBarrier
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Bases

/-! A simultaneous barrier estimate for continuous paths. -/

open MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- If the finite-grid barrier budgets vanish, almost surely at each date
some member of the sequence lies below or at the barrier. -/
theorem continuousBarrier {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T)
    (F : ℕ → Icc (0 : ℝ) T → Ω → ℝ)
    (hm : ∀ n t, Measurable (F n t)) (hi : ∀ n t, Integrable (F n t) P)
    (hn : ∀ n t, 0 ≤ᵐ[P] F n t)
    (hc : ∀ n ω, Continuous (fun t => F n t ω))
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n (I : Finset (Icc (0 : ℝ) T)) (s t : Icc (0 : ℝ) T),
      (∀ i ∈ I, i ≤ s) → s ≤ t →
      (∫ ω in {ω | ∀ i ∈ I, F n i ω ≤ 1/2}, F n t ω ∂P) -
        (∫ ω in {ω | ∀ i ∈ I, F n i ω ≤ 1/2}, F n s ω ∂P) ≤ b n*(t.val-s.val))
    (hl : Tendsto (fun n => (∫ ω, F n ⟨0, le_rfl, hT⟩ ω ∂P) + b n*T) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ) T, ∃ n : ℕ, F n t ω ≤ 1/2 := by
  let : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ) T)
  have hl' : Tendsto (fun n => 2*((∫ ω, F n ⟨0, le_rfl, hT⟩ ω ∂P) + b n*T))
      atTop (𝓝 0) := by simpa only [mul_zero] using hl.const_mul (2 : ℝ)
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top P _)]
  refine le_antisymm (ge_of_tendsto' hl' ?_) measureReal_nonneg
  intro n
  let A (j : ℕ) := {ω | 1/2 < F n (d j) ω}
  have hsub : {ω | ¬ ∀ t, ∃ m, F m t ω ≤ 1/2} ⊆ ⋃ j, A j := by
    intro ω hω
    by_contra hno
    apply hω
    intro t
    refine ⟨n, le_of_not_gt fun ht => ?_⟩
    have ho : IsOpen {u | 1/2 < F n u ω} := isOpen_lt continuous_const (hc n ω)
    obtain ⟨j, hj⟩ := hd.exists_mem_open ho ⟨t, ht⟩
    exact hno (mem_iUnion.mpr ⟨j, hj⟩)
  have hlim : Tendsto (fun k => P.real (accumulate A k)) atTop (𝓝 (P.real (⋃ j, A j))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_accumulate (μ := P) (s := A))
  refine (measureReal_mono hsub).trans (le_of_tendsto' hlim ?_)
  intro k
  refine le_trans ?_ (gridBarrier P hT (F n) (hm n) (hi n) (hn n) (b n)
    (hb n) (h n) ((Finset.range (k+1)).image d))
  refine measureReal_mono ?_ (measure_ne_top P _)
  intro ω hω
  obtain ⟨j, hj, hj'⟩ := mem_accumulate.mp hω
  exact ⟨d j, Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), hj'⟩

end DufetelleMath.MeasureTheory
