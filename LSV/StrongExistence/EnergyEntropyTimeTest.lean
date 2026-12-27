/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyCenteredEntropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! A weak time test of an exact entropy balance retains the genuine
initial value, even when the density was only specified almost everywhere. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- An absolutely continuous entropy primitive determines the bounded
entropy and the distributional time identity with its initial term. -/
theorem conditional_entropy_time_test_of_primitive {T : ℝ} (hT : 0 < T)
    (E f : ℝ → ℝ) (E₀ : ℝ) (hf : Integrable f (activeTimeMeasure T))
    (h : E =ᵐ[activeTimeMeasure T] fun t => E₀+(∫ r in 0..t, f r)) :
    MemLp E ∞ (activeTimeMeasure T) ∧
    ∀ β : scalarCompactTests, β T = 0 →
      -(∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-E₀*β 0 =
        ∫ t, β t*f t ∂activeTimeMeasure T := by
  let H := fun t => E₀+(∫ r in 0..t, f r)
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf
  have Hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => E₀) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => E₀)).contDiffOn.absolutelyContinuousOnInterval
  have hH : AbsolutelyContinuousOnInterval H 0 T :=
    Hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hme : ∀ᵐ t ∂activeTimeMeasure T, t∈Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hHc : ContinuousOn H (Icc 0 T) := by simpa only [uIcc_of_le hT.le] using hH.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hHc
  have bH : MemLp H ∞ (activeTimeMeasure T) :=
    memLp_top_of_bound ((hHc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) B
      (hme.mono (fun _ ht => hB _ (Ioc_subset_Icc_self ht)))
  refine ⟨bH.ae_eq h.symm,?_⟩
  intro β hβT
  have cβ : AbsolutelyContinuousOnInterval (β : ℝ → ℝ) 0 T :=
    (β.property.1.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).contDiffOn.absolutelyContinuousOnInterval
  have eD : (fun t => deriv H t) =ᵐ[activeTimeMeasure T] f := by
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral, hme] with t ht ht'
    exact ((ht (by rw [uIcc_of_le hT.le]; exact Ioc_subset_Icc_self ht') 0 left_mem_uIcc).const_add E₀).deriv
  have hp := hH.integral_mul_deriv_eq_deriv_mul cβ
  rw [intervalIntegral.integral_of_le hT.le,intervalIntegral.integral_of_le hT.le,hβT,mul_zero,
    show H 0=E₀ by simp [H],zero_sub] at hp
  have e₁ : (∫ t, H t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T) =
      ∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T :=
    integral_congr_ae (h.mono (fun t ht => by
      change H t*deriv (β : ℝ → ℝ) t=deriv (β : ℝ → ℝ) t*E t
      rw [show H t=E t from ht.symm,mul_comm]))
  have e₂ : (∫ t, deriv H t*β t ∂activeTimeMeasure T) =
      ∫ t, β t*f t ∂activeTimeMeasure T :=
    integral_congr_ae (eD.mono (fun t ht => by
      change deriv H t*β t=β t*f t
      rw [show deriv H t=f t from ht,mul_comm]))
  change (∫ t, H t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T) =
    -(E₀*β 0)-(∫ t, deriv H t*β t ∂activeTimeMeasure T) at hp
  rw [e₁,e₂] at hp
  linarith only [hp]

end LSV
