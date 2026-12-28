/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotConservation

/-! A dissipative vector primitive vanishes. The damping is allowed
to vanish, and the observation is measured in a weaker pivot norm. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

theorem vectorPrimitive_eq_zero_of_nonpos (f : ℝ → W)
    (hi : IntegrableOn f (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⟪∫ r in (0:ℝ)..t, f r, f t⟫_ℝ ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (∫ r in (0:ℝ)..t, f r) = 0 := by
  have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hi.mono_set (Ioc_subset_Ioc_right ht.2))
  have he := integral_pivotPrimitive_energy ht.1 (ContinuousLinearMap.id ℝ W) f hw
  change ‖∫ r in (0:ℝ)..t, f r‖^2 =
    ∫ r in (0:ℝ)..t, 2 * ⟪∫ s in (0:ℝ)..r, f s, f r⟫_ℝ at he
  have hn : ‖∫ r in (0:ℝ)..t, f r‖^2 ≤ 0 := by
    rw [he,intervalIntegral.integral_of_le ht.1]
    apply integral_nonpos_of_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) h]
      with r hr
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))

theorem observation_eq_zero_of_damped_primitive (R : W →L[ℝ] H) (hR : Function.Injective R)
    (y : ℝ → W) (b : ℝ → ℝ)
    (hb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ b t)
    (hi : IntegrableOn (fun s => (-b s) • y s) (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ⟪∫ r in (0:ℝ)..t, (-b r) • y r, y t⟫_ℝ = ‖R (y t)‖^2) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t = 0 := by
  let f (s : ℝ) := (-b s) • y s
  have hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⟪∫ r in (0:ℝ)..t, f r, f t⟫_ℝ ≤ 0 := by
    filter_upwards [hb,h] with t ht he
    change ⟪∫ r in (0:ℝ)..t, (-b r) • y r, (-b t) • y t⟫_ℝ ≤ 0
    rw [real_inner_smul_right,he]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t he ht
  change ⟪∫ r in (0:ℝ)..t, f r, y t⟫_ℝ = _ at he
  rw [vectorPrimitive_eq_zero_of_nonpos f hi hd (Ioc_subset_Icc_self ht),inner_zero_left] at he
  apply hR
  rw [map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)

end DufetelleMath.Analysis
