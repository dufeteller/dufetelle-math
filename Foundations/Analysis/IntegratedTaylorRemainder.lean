/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.OrderedIntegralRemainder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! An integrated second-order Taylor bound for absolutely continuous
parameter segments. -/

open Real Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

private theorem unit_interval_taylor_of_ac {f d e : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hd : AbsolutelyContinuousOnInterval d 0 1)
    (h₁ : deriv f =ᵐ[volume.restrict (Ioc 0 1)] d)
    (h₂ : deriv d =ᵐ[volume.restrict (Ioc 0 1)] e) :
    f 1-f 0-d 0 = ∫ t in (0:ℝ)..1, (1-t)*e t := by
  let w := fun t : ℝ => 1-t
  have hw (t : ℝ) : HasDerivAt w (-1) t := (hasDerivAt_id t).const_sub 1
  have hwAC : AbsolutelyContinuousOnInterval w 0 1 :=
    ((show ContDiff ℝ 1 w from contDiff_const.sub contDiff_id).contDiffOn (s := uIcc 0 1)).absolutelyContinuousOnInterval
  have hF := hf.integral_deriv_eq_sub
  have hE := hwAC.integral_mul_deriv_eq_deriv_mul hd
  have hEd : (∫ t in (0:ℝ)..1, deriv w t*d t) = -(∫ t in (0:ℝ)..1, d t) := by
    simp_rw [fun t => (hw t).deriv,neg_one_mul,intervalIntegral.integral_neg]
  rw [hEd] at hE
  have h₁' : (∫ t in (0:ℝ)..1, deriv f t) = ∫ t in (0:ℝ)..1, d t := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae h₁
  have h₂' : (∫ t in (0:ℝ)..1, w t*deriv d t) = ∫ t in (0:ℝ)..1, w t*e t := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [h₂] with t ht
    rw [ht]
  rw [h₁'] at hF
  rw [← h₂',hE,hF]
  simp [w]
  ring

/-- A uniform integral bound on the second variations along a unit
segment gives the integrated Taylor estimate with the factor one
half. Joint integrability is needed only for the second variation. -/
theorem abs_integral_taylor_remainder_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (F D E : ℝ → Ω → ℝ) {M : ℝ}
    (hF0 : Integrable (F 0) μ) (hF1 : Integrable (F 1) μ) (hD0 : Integrable (D 0) μ)
    (hE : Integrable (Function.uncurry E) ((volume.restrict (Ioc 0 1)).prod μ))
    (hPaths : ∀ᵐ ω ∂μ,
      AbsolutelyContinuousOnInterval (fun t => F t ω) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => D t ω) 0 1 ∧
      (deriv (fun t => F t ω) =ᵐ[volume.restrict (Ioc 0 1)] fun t => D t ω) ∧
      (deriv (fun t => D t ω) =ᵐ[volume.restrict (Ioc 0 1)] fun t => E t ω))
    (hBound : ∀ᵐ t ∂volume.restrict (Ioc 0 1), (∫ ω, |E t ω| ∂μ) ≤ M) :
    |(∫ ω, F 1 ω ∂μ) - (∫ ω, F 0 ω ∂μ) - (∫ ω, D 0 ω ∂μ)| ≤ M/2 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let w := fun t : ℝ => 1-t
  let W := fun t ω => w t*E t ω
  have hWM : AEStronglyMeasurable (Function.uncurry W) (ν.prod μ) :=
    ((measurable_const.sub measurable_fst).aestronglyMeasurable).mul hE.aestronglyMeasurable
  have hwt : ∀ᵐ t ∂ν, 0 ≤ w t ∧ w t ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩
  have hW : Integrable (Function.uncurry W) (ν.prod μ) := by
    apply hE.norm.mono' hWM
    have hwM : Measurable (fun z : ℝ × Ω => w z.1) := measurable_const.sub measurable_fst
    have hWT : ∀ᵐ z ∂ν.prod μ, 0 ≤ w z.1 ∧ w z.1 ≤ 1 :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hwM).inter
        (measurableSet_le hwM measurable_const))).2 (hwt.mono fun _ ht => ae_of_all _ fun _ => ht)
    filter_upwards [hWT] with z hz
    change ‖w z.1*E z.1 z.2‖ ≤ ‖E z.1 z.2‖
    rw [norm_mul,Real.norm_of_nonneg hz.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  have hEq : (fun ω => F 1 ω-F 0 ω-D 0 ω) =ᵐ[μ] fun ω => ∫ t, W t ω ∂ν := by
    filter_upwards [hPaths] with ω hω
    rw [← show (∫ t in (0:ℝ)..1, W t ω) = ∫ t, W t ω ∂ν from
      intervalIntegral.integral_of_le zero_le_one]
    exact unit_interval_taylor_of_ac hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
  have hIntSub : Integrable (fun ω => F 1 ω-F 0 ω) μ := hF1.sub hF0
  rw [← integral_sub hF1 hF0,← integral_sub hIntSub hD0,integral_congr_ae hEq,
    ← integral_integral_swap hW]
  have hW₁ : Integrable (fun t => ∫ ω, W t ω ∂μ) ν := hW.integral_prod_left
  have hWE (t : ℝ) : |∫ ω, W t ω ∂μ| ≤ |w t| *(∫ ω, |E t ω| ∂μ) := by
    rw [show (∫ ω, W t ω ∂μ) = w t*(∫ ω, E t ω ∂μ) from integral_const_mul _ _,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ) (E t)) (abs_nonneg _)
  have hI : Integrable (fun t => w t*M) ν := by
    have hWInt : IntervalIntegrable w volume 0 1 :=
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    exact (hWInt.1).mul_const M
  have hInt : (∫ t, w t*M ∂ν) = M/2 := by
    rw [show (∫ t, w t*M ∂ν) = ∫ t in (0:ℝ)..1, w t*M from
      (intervalIntegral.integral_of_le zero_le_one).symm,
      intervalIntegral.integral_mul_const]
    have he : (∫ t in (0:ℝ)..1, w t) = (1:ℝ)/2 := by
      change (∫ t in (0:ℝ)..1, 1-t) = _
      have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1:ℝ))) hi,
        intervalIntegral.integral_const,integral_id]
      norm_num
    rw [he]
    ring
  calc
    _ ≤ ∫ t, |∫ ω, W t ω ∂μ| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := ν) (fun t => ∫ ω, W t ω ∂μ)
    _ ≤ ∫ t, w t*M ∂ν := by
      apply integral_mono_ae hW₁.abs hI
      filter_upwards [hwt,hBound] with t ht hB
      exact (hWE t).trans (by rw [abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left hB ht.1)
    _ = _ := hInt

/-- If the parameter segments represent a price and the integrated first
variation is a bounded linear functional, their uniform quadratic
density budget gives the Fréchet derivative of the price. -/
theorem hasFDerivAt_of_integrated_ac_segments
    {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure Ω) [SFinite μ] (P : X → ℝ) (L : X →L[ℝ] ℝ) (x : X) {C : ℝ} (hC : 0 ≤ C)
    (hSegments : ∀ᶠ v in 𝓝 (0 : X), ∃ F D E : ℝ → Ω → ℝ,
      P x = (∫ ω, F 0 ω ∂μ) ∧ P (x+v) = (∫ ω, F 1 ω ∂μ) ∧ L v = (∫ ω, D 0 ω ∂μ) ∧
      Integrable (F 0) μ ∧ Integrable (F 1) μ ∧ Integrable (D 0) μ ∧
      Integrable (Function.uncurry E) ((volume.restrict (Ioc 0 1)).prod μ) ∧
      (∀ᵐ ω ∂μ,
        AbsolutelyContinuousOnInterval (fun t => F t ω) 0 1 ∧
        AbsolutelyContinuousOnInterval (fun t => D t ω) 0 1 ∧
        (deriv (fun t => F t ω) =ᵐ[volume.restrict (Ioc 0 1)] fun t => D t ω) ∧
        (deriv (fun t => D t ω) =ᵐ[volume.restrict (Ioc 0 1)] fun t => E t ω)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 1), (∫ ω, |E t ω| ∂μ) ≤ C*‖v‖^2)) :
    HasFDerivAt P L x := by
  apply hasFDerivAt_of_quadratic_remainder P L x (C := C/2) (by positivity)
  filter_upwards [hSegments] with v hv
  obtain ⟨F,D,E,hP0,hP1,hL,hF0,hF1,hD0,hE,hPaths,hBound⟩ := hv
  rw [Real.norm_eq_abs,hP0,hP1,hL]
  exact (abs_integral_taylor_remainder_le μ F D E hF0 hF1 hD0 hE hPaths hBound).trans_eq (by ring)

end DufetelleMath.Analysis
