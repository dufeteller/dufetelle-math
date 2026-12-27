/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Zero boundary traces for integrable singular fluxes. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The zero trace follows from the integrability of the flux derivative
and of the flux divided by the distance to the boundary. A strictly
positive or negative trace would produce a nonintegrable inverse. -/
theorem tendsto_zero_of_integrable_flux_div
    {T : ℝ} (hT : 0 < T) {flux gradient : ℝ → ℝ}
    (hgradient : IntervalIntegrable gradient volume 0 T)
    (hbalance : ∀ x ∈ Ioc 0 T, flux x = flux T - ∫ y in x..T, gradient y)
    (hflux : IntegrableOn (fun x => flux x / x) (Ioo 0 T)) :
    Tendsto flux (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F (x : ℝ) := flux T - (∫ y in 0..T, gradient y) + ∫ y in 0..x, gradient y
  have hF : ContinuousOn F (Icc 0 T) := by
    refine continuousOn_const.add ?_
    rw [← uIcc_of_le hT.le]
    exact intervalIntegral.continuousOn_primitive_interval' hgradient left_mem_uIcc
  have hEq (x : ℝ) (hx : x ∈ Ioc 0 T) : flux x = F x := by
    have h₁ : IntervalIntegrable gradient volume 0 x :=
      hgradient.mono_set (by rw [uIcc_of_le hx.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hx.2)
    have h₂ : IntervalIntegrable gradient volume x T :=
      hgradient.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hx.1.le)
    rw [hbalance x hx]
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    abel
  have hFzero : F 0 = 0 := by
    by_contra hn
    have hnorm : 0 < |F 0| := abs_pos.mpr hn
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hF 0 ⟨le_rfl, hT.le⟩)
      (|F 0| / 2) (by positivity)
    let b := min T δ
    have hb : 0 < b := lt_min hT hδ
    have hbT : b ≤ T := min_le_left _ _
    have hbδ : b ≤ δ := min_le_right _ _
    have hlower (x : ℝ) (hx : x ∈ Ioo 0 b) : |F 0| / 2 ≤ |flux x| := by
      have hDist : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2.trans_le hbδ
      have h := hclose ⟨hx.1.le, hx.2.le.trans hbT⟩ hDist
      rw [Real.dist_eq] at h
      have htri := abs_add_le (F x) (-(F x - F 0))
      rw [show F x + -(F x - F 0) = F 0 by ring, abs_neg] at htri
      rw [hEq x ⟨hx.1, hx.2.le.trans hbT⟩]
      linarith only [h, htri]
    have hsmall : IntegrableOn (fun x => flux x / x) (Ioo 0 b) :=
      hflux.mono_set (Ioo_subset_Ioo_right hbT)
    have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 b) := by
      refine (hsmall.norm.const_mul (2 / |F 0|)).mono' measurable_inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      change ‖x⁻¹‖ ≤ (2 / |F 0|) * ‖flux x / x‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_div, abs_of_pos hx.1]
      have hc : 1 ≤ (2 / |F 0|) * |flux x| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hnorm, one_mul]
        linarith only [hlower x hx]
      calc
        x⁻¹ = 1 * x⁻¹ := (one_mul _).symm
        _ ≤ ((2 / |F 0|) * |flux x|) * x⁻¹ :=
          mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hx.1.le)
        _ = _ := by rw [div_eq_mul_inv (|flux x|)]; ring
    have hBad := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hb).mp
      (by simpa only [Real.rpow_neg_one] using hinv)
    exact (lt_irrefl _ hBad)
  have hdomain : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF 0 ⟨le_rfl, hT.le⟩).mono_left hdomain
  rw [hFzero] at hlim
  apply hlim.congr'
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  exact hnear.mono (fun x hx => (hEq x hx).symm)

end DufetelleMath.Analysis
