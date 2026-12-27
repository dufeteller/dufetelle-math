/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! Event measures and uniqueness for continuous real linear functionals on a finite L² space. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

private theorem positiveL2_indicator_apply (L : Lp ℝ 2 μ →L[ℝ] ℝ)
    (A : Set α) (hA : MeasurableSet A) :
    L (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)) =
      ∫ a in A, (toDual ℝ (Lp ℝ 2 μ)).symm L a ∂μ := by
  rw [← L2.inner_indicatorConstLp_one hA (measure_ne_top μ A), real_inner_comm, toDual_symm_apply]

/-- A positive continuous linear functional on real L² induces a measure on events.
Its density is the Riesz representative of the functional. -/
theorem exists_eventMeasure_of_positiveL2 (L : Lp ℝ 2 μ →L[ℝ] ℝ)
    (hp : ∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) → 0 ≤ L v) :
    ∃ ν : Measure α, ∀ A : Set α, ∀ hA : MeasurableSet A,
      ν A = ENNReal.ofReal (L (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))) := by
  let g := (toDual ℝ (Lp ℝ 2 μ)).symm L
  have hi : Integrable g μ := (Lp.memLp g).integrable fact_one_le_two_ennreal.elim
  have hg : 0 ≤ᵐ[μ] g := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hi (fun A hA _ => ?_)
    rw [← positiveL2_indicator_apply L A hA]
    apply hp
    filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 μ _ A hA (measure_ne_top μ A) (1 : ℝ)]
      with a ha
    rw [ha]
    by_cases h : a ∈ A <;> simp [h]
  refine ⟨μ.withDensity (fun a => ENNReal.ofReal (g a)), ?_⟩
  intro A hA
  rw [withDensity_apply _ hA, positiveL2_indicator_apply L A hA]
  exact (ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_restrict_of_ae hg)).symm

/-- Values on scalar indicators determine a continuous linear functional on real L². -/
theorem eq_of_indicatorConstLp (L M : Lp ℝ 2 μ →L[ℝ] ℝ)
    (h : ∀ A : Set α, ∀ hA : MeasurableSet A,
      L (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)) =
      M (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))) :
    L = M := by
  apply (toDual ℝ (Lp ℝ 2 μ)).symm.injective
  apply Lp.ext
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable fact_one_le_two_ennreal.elim)
    ((Lp.memLp _).integrable fact_one_le_two_ennreal.elim) ?_
  intro A hA _
  rw [← positiveL2_indicator_apply L A hA, ← positiveL2_indicator_apply M A hA]
  exact h A hA

end DufetelleMath.MeasureTheory
