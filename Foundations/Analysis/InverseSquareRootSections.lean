/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The inverse-square-root chain rule for a single absolutely continuous
section under a weighted derivative bound. -/

open Filter MeasureTheory Set
open scoped Topology
set_option autoImplicit false

namespace LSV

private theorem invSqrt_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.sqrt y)⁻¹) (-(1 : ℝ) / (2 * (Real.sqrt x)^3)) x := by
  have hr := Real.sqrt_pos.mpr hx
  have h := (Real.hasDerivAt_sqrt hx.ne').inv hr.ne'
  convert h using 1
  field_simp [hr.ne']

private theorem invSqrt_contDiffOn {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContDiffOn ℝ 1 (fun y : ℝ => (Real.sqrt y)⁻¹) s := by
  intro x hx
  have hp : 0 < x := hs hx
  exact ((Real.contDiffAt_sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').contDiffWithinAt

private theorem absolutelyContinuous_invSqrt_of_pointwise_positive
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hpos : ∀ x ∈ uIcc a b, 0 < f x) :
    AbsolutelyContinuousOnInterval (fun x => (Real.sqrt (f x))⁻¹) a b := by
  obtain ⟨x, hx, hxmin⟩ :=
    isCompact_uIcc.exists_isMinOn ⟨a, left_mem_uIcc⟩ hf.continuousOn
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨K, hK⟩ := (invSqrt_contDiffOn (s := Icc (f x) C)
    (fun _ hy => (hpos x hx).trans_le hy.1)).exists_lipschitzOnWith
      (by norm_num) (convex_Icc (f x) C) isCompact_Icc
  apply hK.comp_absolutelyContinuousOnInterval _ hf
  intro y hy
  exact ⟨hxmin hy, (le_abs_self (f y)).trans (by simpa only [Real.norm_eq_abs] using hC y hy)⟩

private theorem invSqrt_comp_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x) :
    deriv (fun y => (Real.sqrt (f y))⁻¹) x = -deriv f x / (2 * (Real.sqrt (f x))^3) := by
  have h := ((invSqrt_hasDerivAt hpos).comp x hf.hasDerivAt).deriv
  change deriv (fun y => (Real.sqrt (f y))⁻¹) x = _ at h
  rw [h]
  ring

/-- On one compact section, almost everywhere positivity and integrability of
the weighted derivative rule out any zero of the absolutely continuous moment.
No common positive lower bound over sections is required. The proof estimates
the regularized inverse square roots before letting the shift tend to zero. -/
theorem inverse_sqrt_absolutelyContinuous_section {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hn : ∀ x ∈ uIcc a b, 0 ≤ f x)
    (hp : ∀ᵐ x ∂volume.restrict (uIcc a b), 0 < f x)
    (hE : IntegrableOn (fun x => -deriv f x / (2 * (Real.sqrt (f x))^3)) (uIcc a b)) :
    (∀ x ∈ uIcc a b, 0 < f x) ∧
      AbsolutelyContinuousOnInterval (fun x => (Real.sqrt (f x))⁻¹) a b ∧
      ∀ᵐ x ∂volume.restrict (uIcc a b),
        deriv (fun y => (Real.sqrt (f y))⁻¹) x = -deriv f x / (2 * (Real.sqrt (f x))^3) := by
  have hμne : volume.restrict (uIcc a b) ≠ 0 := by
    intro he
    have hh := congrArg (fun μ : Measure ℝ => μ univ) he
    simp [Measure.restrict_apply, uIcc_of_le hab.le, Real.volume_Icc,
      ENNReal.ofReal_eq_zero, not_le.mpr hab] at hh
  let : NeBot (ae (volume.restrict (uIcc a b))) := ae_neBot.2 hμne
  obtain ⟨z, hz, hzpos⟩ := ((ae_restrict_mem measurableSet_uIcc).and hp).exists
  let G := fun x => -deriv f x / (2 * (Real.sqrt (f x))^3)
  have hGi : IntegrableOn (fun x => |G x|) (uIcc a b) := hE.abs
  let C := (Real.sqrt (f z))⁻¹ + ∫ x in uIcc a b, |G x|
  have hdiff : ∀ᵐ x ∂volume.restrict (uIcc a b), DifferentiableAt ℝ f x := by
    rw [ae_restrict_iff' measurableSet_uIcc]
    exact hf.ae_differentiableAt
  have hbounded (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : x ∈ uIcc a b) :
      (Real.sqrt (f x + ε))⁻¹ ≤ C := by
    let A := fun u => (Real.sqrt (f u + ε))⁻¹
    have hfa : AbsolutelyContinuousOnInterval (fun u => f u + ε) a b := by
      simpa only [AbsolutelyContinuousOnInterval, dist_add_right] using hf
    have hAa : AbsolutelyContinuousOnInterval A a b :=
      absolutelyContinuous_invSqrt_of_pointwise_positive hfa
        (fun u hu => add_pos_of_nonneg_of_pos (hn u hu) hε)
    have hsub : uIcc z x ⊆ uIcc a b := uIcc_subset_uIcc hz hx
    have hFTC := (hAa.mono hsub).integral_deriv_eq_sub
    have hderiv : ∀ᵐ u ∂volume.restrict (uIcc a b), ‖deriv A u‖ ≤ |G u| := by
      filter_upwards [hp, hdiff] with u hu hd
      have hpos : 0 < f u + ε := add_pos hu hε
      have hd' := invSqrt_comp_deriv (hd.add_const ε) hpos
      rw [deriv_add_const] at hd'
      change deriv A u = -deriv f u / (2 * (Real.sqrt (f u + ε))^3) at hd'
      rw [hd', Real.norm_eq_abs, abs_div, abs_div]
      have hden₁ : 0 < 2 * (Real.sqrt (f u))^3 := by positivity
      have hden₂ : 0 < 2 * (Real.sqrt (f u + ε))^3 := by positivity
      rw [abs_of_pos hden₁, abs_of_pos hden₂]
      apply div_le_div_of_nonneg_left (abs_nonneg _) hden₁
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)) _
    have hbnd : |A x - A z| ≤ ∫ u in uIcc a b, |G u| := by
      rw [← hFTC, ← Real.norm_eq_abs]
      calc
        ‖∫ u in z..x, deriv A u‖ ≤ abs (∫ u in z..x, |G u|) :=
          intervalIntegral.norm_integral_le_abs_of_norm_le
            (hderiv.filter_mono (ae_mono (Measure.restrict_mono (uIoc_subset_uIcc.trans hsub) le_rfl)))
            (intervalIntegrable_iff.mpr (hGi.mono_set (uIoc_subset_uIcc.trans hsub)))
        _ = ∫ u in uIoc z x, |G u| := by
          rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, abs_of_nonneg
            (integral_nonneg (fun _ => abs_nonneg _))]
        _ ≤ ∫ u in uIcc a b, |G u| :=
          setIntegral_mono_set hGi (ae_of_all _ (fun _ => abs_nonneg _))
            (uIoc_subset_uIcc.trans hsub).eventuallySubset
    have hAz : A z ≤ (Real.sqrt (f z))⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr (add_pos hzpos hε)) (Real.sqrt_pos.mpr hzpos)).mpr
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le))
    change A x ≤ C
    dsimp only [C]
    linarith [le_abs_self (A x - A z)]
  have hpositive (x : ℝ) (hx : x ∈ uIcc a b) : 0 < f x := by
    by_contra! h
    have hzero := le_antisymm h (hn x hx)
    let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
    have he : Tendsto e atTop (𝓝 0) := by
      simpa only [e, Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hh (n : ℕ) : 1 ≤ C * Real.sqrt (e n) := by
      have hen : 0 < e n := by dsimp [e]; positivity
      have hb := hbounded (e n) hen x hx
      rw [hzero, zero_add, ← one_div] at hb
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hen)).mp hb
    have hl := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using
        tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp he)) hh
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hl
  refine ⟨hpositive, absolutelyContinuous_invSqrt_of_pointwise_positive hf hpositive, ?_⟩
  filter_upwards [hp, hdiff] with x hx hd
  exact invSqrt_comp_deriv hd hx

end LSV
