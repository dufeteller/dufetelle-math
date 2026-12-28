/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Variation of constants for continuous paths with dissipative drift. -/

open Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The kernel of the dissipative response has mass at most one,
with no upper bound on the cumulative damping. -/
theorem integral_dampedVolterraKernel_eq {A : ℝ → ℝ} (hA : Continuous A) (t : ℝ) :
    (∫ s in (0:ℝ)..t, A s*Real.exp (-(∫ r in s..t, A r))) =
      1-Real.exp (-(∫ r in (0:ℝ)..t, A r)) := by
  let P := fun s : ℝ => ∫ r in (0:ℝ)..s, A r
  have hP (s : ℝ) : HasDerivAt P (A s) s :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hAInt (s : ℝ) : -(∫ r in s..t, A r) = P s-P t := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hA.intervalIntegrable 0 s) (hA.intervalIntegrable s t)
    change P s + (∫ r in s..t, A r) = P t at h
    linarith only [h]
  have hd (s : ℝ) : HasDerivAt (fun v => Real.exp (P v-P t))
      (A s*Real.exp (-(∫ r in s..t, A r))) s := by
    simpa only [hAInt,mul_comm] using ((hP s).sub_const (P t)).exp
  have hC : Continuous (fun s => A s*Real.exp (-(∫ r in s..t, A r))) := by
    simp only [hAInt]
    exact hA.mul ((continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt).sub
      continuous_const).rexp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hC.intervalIntegrable _ _), hAInt 0, sub_self, Real.exp_zero]

/-- The input path can be merely continuous. Differentiation applies to
the integrated damping, so the identity also applies to a fixed sample
path of additive stochastic forcing. -/
theorem dampedVolterra_response_eq_on {A J D : ℝ → ℝ} (hA : Continuous A)
    (hJ : Continuous J) (hD : Continuous D)
    {t : ℝ} (ht : 0 ≤ t)
    (hEquation : ∀ s ∈ Icc 0 t, D s = J s-(∫ r in (0:ℝ)..s, A r*D r)) :
    D t = J t-(∫ s in (0:ℝ)..t, A s*Real.exp (-(∫ r in s..t, A r))*J s) := by
  let P := fun s : ℝ => ∫ r in (0:ℝ)..s, A r
  let E := fun s : ℝ => ∫ r in (0:ℝ)..s, A r*D r
  have hP (s : ℝ) : HasDerivAt P (A s) s :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hAD := hA.mul hD
  have hE (s : ℝ) : HasDerivAt E (A s*D s) s :=
    intervalIntegral.integral_hasDerivAt_right (hAD.intervalIntegrable _ _)
      hAD.aestronglyMeasurable.stronglyMeasurableAtFilter hAD.continuousAt
  have hPC : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  have hEC : Continuous E := continuous_iff_continuousAt.mpr fun s => (hE s).continuousAt
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun v => Real.exp (P v)*E v) (Real.exp (P s)*A s*J s) s := by
    convert ((hP s).exp.mul (hE s)) using 1
    have hLocal : D s = J s-E s := hEquation s ⟨hs.1.le,hs.2.le⟩
    rw [hLocal]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hPC.rexp.mul hEC).continuousOn hd ((hPC.rexp.mul hA).mul hJ |>.intervalIntegrable 0 t)
  change (∫ s in (0:ℝ)..t, Real.exp (P s)*A s*J s) =
    Real.exp (P t)*E t-Real.exp (P 0)*E 0 at hFTC
  have hZero : E 0 = 0 := intervalIntegral.integral_same
  rw [hZero,mul_zero,sub_zero] at hFTC
  have hKernel (s : ℝ) :
      A s*Real.exp (-(∫ r in s..t, A r))*J s =
        (Real.exp (P t))⁻¹*(Real.exp (P s)*A s*J s) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hA.intervalIntegrable 0 s) (hA.intervalIntegrable s t)
    change P s + (∫ r in s..t, A r) = P t at h
    have hArg : -(∫ r in s..t, A r) = P s-P t := by linarith only [h]
    rw [hArg,Real.exp_sub,div_eq_mul_inv]
    ring
  simp_rw [hKernel]
  rw [intervalIntegral.integral_const_mul,hFTC,← mul_assoc,inv_mul_cancel₀
    (Real.exp_pos _).ne',one_mul]
  exact hEquation t ⟨ht,le_rfl⟩

theorem dampedVolterra_response_eq {A J D : ℝ → ℝ} (hA : Continuous A)
    (hJ : Continuous J) (hD : Continuous D)
    (hEquation : ∀ s ≥ 0, D s = J s-(∫ r in (0:ℝ)..s, A r*D r))
    {t : ℝ} (ht : 0 ≤ t) :
    D t = J t-(∫ s in (0:ℝ)..t, A s*Real.exp (-(∫ r in s..t, A r))*J s) :=
  dampedVolterra_response_eq_on hA hJ hD ht (fun s hs => hEquation s hs.1)

/-- The response preserves the pathwise (2\sup |J|) estimate uniformly
in nonnegative damping, including trajectories that visit zero. -/
theorem abs_dampedVolterra_response_le_on {A J D : ℝ → ℝ} (hA : Continuous A)
    (hJ : Continuous J) (hD : Continuous D)
    {t B : ℝ} (ht : 0 ≤ t)
    (hEquation : ∀ s ∈ Icc 0 t, D s = J s-(∫ r in (0:ℝ)..s, A r*D r))
    (hDamp : ∀ s ∈ Icc 0 t, 0 ≤ A s)
    (hJBound : ∀ s ∈ Icc 0 t, |J s| ≤ B) :
    |D t| ≤ 2*B := by
  let kernel := fun s => A s*Real.exp (-(∫ r in s..t, A r))
  have hK (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ kernel s :=
    mul_nonneg (hDamp s hs) (Real.exp_nonneg _)
  have hKC : Continuous kernel := by
    have h (s : ℝ) : -(∫ r in s..t, A r) = ∫ r in t..s, A r :=
      (intervalIntegral.integral_symm s t).symm
    simp only [kernel,h]
    have hPrimitive : Continuous (fun s : ℝ => ∫ r in t..s, A r) :=
      continuous_iff_continuousAt.mpr fun s =>
        (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable t s)
          hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).continuousAt
    exact hA.mul hPrimitive.rexp
  have hMass : (∫ s in (0:ℝ)..t, kernel s) ≤ 1 := by
    dsimp only [kernel]
    rw [integral_dampedVolterraKernel_eq hA]
    linarith only [Real.exp_nonneg (-(∫ r in (0:ℝ)..t, A r))]
  have hB : 0 ≤ B := (abs_nonneg (J t)).trans (hJBound t ⟨ht,le_rfl⟩)
  have hInt : |∫ s in (0:ℝ)..t, kernel s*J s| ≤ B := calc
    _ ≤ ∫ s in (0:ℝ)..t, |kernel s*J s| := intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0:ℝ)..t, kernel s*B := by
      apply intervalIntegral.integral_mono_on ht ((hKC.mul hJ).abs.intervalIntegrable _ _)
        ((hKC.mul continuous_const).intervalIntegrable _ _)
      intro s hs
      change |kernel s*J s| ≤ kernel s*B
      rw [abs_mul,abs_of_nonneg (hK s hs)]
      exact mul_le_mul_of_nonneg_left (hJBound s hs) (hK s hs)
    _ = (∫ s in (0:ℝ)..t, kernel s)*B := intervalIntegral.integral_mul_const B kernel
    _ ≤ 1*B := mul_le_mul_of_nonneg_right hMass hB
    _ = B := one_mul B
  rw [dampedVolterra_response_eq_on hA hJ hD ht hEquation]
  exact (abs_sub _ _).trans (by linarith only [hJBound t ⟨ht,le_rfl⟩,hInt])

theorem abs_dampedVolterra_response_le {A J D : ℝ → ℝ} (hA : Continuous A)
    (hJ : Continuous J) (hD : Continuous D)
    (hEquation : ∀ s ≥ 0, D s = J s-(∫ r in (0:ℝ)..s, A r*D r))
    {t B : ℝ} (ht : 0 ≤ t) (hDamp : ∀ s ∈ Icc 0 t, 0 ≤ A s)
    (hJBound : ∀ s ∈ Icc 0 t, |J s| ≤ B) :
    |D t| ≤ 2*B :=
  abs_dampedVolterra_response_le_on hA hJ hD ht (fun s hs => hEquation s hs.1) hDamp hJBound

end DufetelleMath.Analysis
