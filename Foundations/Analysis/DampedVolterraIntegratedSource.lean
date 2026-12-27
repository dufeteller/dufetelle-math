/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DampedVolterraResponse
import Mathlib.Data.Fin.VecNotation

/-! Variation of constants with a cumulative source. -/

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- For a cumulative source the dissipative response is the integral of
the source density against the exponential damping kernel. -/
theorem dampedVolterra_response_eq_integrated_source
    {A b D : ℝ → ℝ} (hA : Continuous A) (hb : Continuous b) (hD : Continuous D)
    {t : ℝ} (ht : 0 ≤ t)
    (hEquation : ∀ s ∈ Icc 0 t,
      D s = (∫ r in (0 : ℝ)..s,b r)-(∫ r in (0 : ℝ)..s,A r*D r)) :
    D t = ∫ s in (0 : ℝ)..t,Real.exp (-(∫ r in s..t,A r))*b s := by
  let P := fun s : ℝ => ∫ r in (0 : ℝ)..s,A r
  have hP (s : ℝ) : HasDerivAt P (A s) s :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hAD := hA.mul hD
  have hD' (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt D (b s-A s*D s) s := by
    have h₁ := intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 s)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
    have h₂ := intervalIntegral.integral_hasDerivAt_right (hAD.intervalIntegrable 0 s)
      hAD.aestronglyMeasurable.stronglyMeasurableAtFilter hAD.continuousAt
    have hLocal : D =ᶠ[𝓝 s] fun y => (∫ r in (0 : ℝ)..y,b r)-(∫ r in (0 : ℝ)..y,A r*D r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      exact hEquation y (Ioo_subset_Icc_self hy)
    exact (h₁.sub h₂).congr_of_eventuallyEq hLocal
  have hDeriv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun x => Real.exp (P x)*D x) (Real.exp (P s)*b s) s := by
    have h := (hP s).exp.mul (hD' s hs)
    convert h using 1
    ring
  have hPC : Continuous P := continuous_iff_continuousAt.mpr (fun s => (hP s).continuousAt)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hPC.rexp.mul hD).continuousOn hDeriv ((hPC.rexp.mul hb).intervalIntegrable 0 t)
  change (∫ s in (0 : ℝ)..t,Real.exp (P s)*b s) = Real.exp (P t)*D t-Real.exp (P 0)*D 0 at hFTC
  have hD₀ : D 0 = 0 := by simpa only [intervalIntegral.integral_same,sub_zero] using hEquation 0 ⟨le_rfl,ht⟩
  rw [hD₀,mul_zero,sub_zero] at hFTC
  have hE (s : ℝ) : Real.exp (-(∫ r in s..t,A r)) = (Real.exp (P t))⁻¹*Real.exp (P s) := by
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hA.intervalIntegrable 0 s) (hA.intervalIntegrable s t)
    change P s+(∫ r in s..t,A r) = P t at he
    rw [show -(∫ r in s..t,A r) = P s-P t by linarith only [he],Real.exp_sub,div_eq_mul_inv,mul_comm]
  simp_rw [hE,mul_assoc,intervalIntegral.integral_const_mul,hFTC,← mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos (P t)).ne',one_mul]

/-- A finite-variation forcing costs at most its total variation in a
dissipative linear equation. -/
theorem abs_dampedVolterra_response_le_integral_abs_source
    {A b D : ℝ → ℝ} (hA : Continuous A) (hb : Continuous b) (hD : Continuous D)
    {t : ℝ} (ht : 0 ≤ t) (hA₀ : ∀ s ∈ Icc 0 t, 0 ≤ A s)
    (hEq : ∀ s ∈ Icc 0 t,
      D s = (∫ r in (0 : ℝ)..s,b r)-(∫ r in (0 : ℝ)..s,A r*D r)) :
    |D t| ≤ ∫ s in (0 : ℝ)..t,|b s| := by
  rw [dampedVolterra_response_eq_integrated_source hA hb hD ht hEq]
  have hC : Continuous (fun s => Real.exp (-(∫ r in s..t,A r))*b s) := by
    have hP := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hA.intervalIntegrable a b) t
    have hI : Continuous (fun s => -(∫ r in s..t,A r)) := by
      simpa only [intervalIntegral.integral_symm (a := t) (b := _), neg_neg] using hP
    exact hI.rexp.mul hb
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on ht (hC.abs.intervalIntegrable _ _)
      (hb.abs.intervalIntegrable _ _) (fun s hs => ?_))
  have hPos := intervalIntegral.integral_nonneg (μ := volume) hs.2
    (fun r hr => hA₀ r ⟨hs.1.trans hr.1,hr.2⟩)
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hPos))

/-- A finite sum of weighted source bounds yields a finite sum of
occupation budgets for the dissipative response. -/
theorem abs_dampedVolterra_response_le_weighted_source
    {A b D : ℝ → ℝ} (hA : Continuous A) (hb : Continuous b) (hD : Continuous D)
    {T : ℝ} (hA₀ : ∀ s ∈ Icc 0 T, 0 ≤ A s)
    (hEq : ∀ s ∈ Icc 0 T,
      D s = (∫ r in (0 : ℝ)..s,b r)-(∫ r in (0 : ℝ)..s,A r*D r))
    {ι : Type*} [Fintype ι] (w : ι → ℝ → ℝ) (c B : ι → ℝ)
    (hw : ∀ i, Continuous (w i)) (hc : ∀ i, 0 ≤ c i)
    (hB : ∀ i, (∫ r in (0 : ℝ)..T,|w i r|) ≤ B i)
    (hSource : ∀ s ∈ Icc 0 T, |b s| ≤ ∑ i,c i*|w i s|) :
    ∀ s ∈ Icc 0 T, |D s| ≤ ∑ i,c i*B i := by
  intro s hs
  have hC : Continuous (fun r => ∑ i,c i*|w i r|) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hw i).abs)
  calc
    _ ≤ ∫ r in (0 : ℝ)..s,|b r| := abs_dampedVolterra_response_le_integral_abs_source hA hb hD hs.1
      (fun r hr => hA₀ r ⟨hr.1,hr.2.trans hs.2⟩) (fun r hr => hEq r ⟨hr.1,hr.2.trans hs.2⟩)
    _ ≤ ∫ r in (0 : ℝ)..s,∑ i,c i*|w i r| := intervalIntegral.integral_mono_on hs.1
      (hb.abs.intervalIntegrable 0 s) (hC.intervalIntegrable 0 s)
      (fun r hr => hSource r ⟨hr.1,hr.2.trans hs.2⟩)
    _ = ∑ i,c i*(∫ r in (0 : ℝ)..s,|w i r|) := by
      rw [intervalIntegral.integral_finsetSum (f := fun i r => c i*|w i r|)
        (fun i _ => (continuous_const.mul (hw i).abs).intervalIntegrable 0 s)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
      have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hw i).abs.intervalIntegrable 0 s) ((hw i).abs.intervalIntegrable s T)
      have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hs.2 (fun r => abs_nonneg (w i r))
      linarith only [hh,h₀,hB i]) (hc i)

/-- A negative Volterra forcing written as three weighted products is
bounded by its coefficient suprema times the integrated weights. -/
theorem abs_dampedVolterra_response_le_occupation_products
    (A X w u v f g h : ℝ → ℝ) (hA : Continuous A) (hX : Continuous X)
    (hw : Continuous w) (hu : Continuous u) (hv : Continuous v)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {T C₀ C₁ C₂ W W₁ W₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hSign : ∀ s ∈ Icc 0 T, 0 ≤ A s)
    (hCoeff : ∀ s ∈ Icc 0 T, |f s| ≤ C₀ ∧ |g s| ≤ C₁ ∧ |h s| ≤ C₂)
    (hW : (∫ r in (0 : ℝ)..T,|w r|) ≤ W) (hW₁ : (∫ r in (0 : ℝ)..T,|u r|) ≤ W₁)
    (hW₂ : (∫ r in (0 : ℝ)..T,|v r|) ≤ W₂)
    (hEq : ∀ s ∈ Icc 0 T, X s = -(∫ r in (0 : ℝ)..s,A r*X r+(w r*f r+u r*g r+v r*h r))) :
    ∀ s ∈ Icc 0 T, |X s| ≤ C₀*W+C₁*W₁+C₂*W₂ := by
  let F := fun r => w r*f r+u r*g r+v r*h r
  let b := fun r => -F r
  let weights : Fin 3 → ℝ → ℝ := ![w,u,v]
  let coeff : Fin 3 → ℝ := ![C₀,C₁,C₂]
  let budgets : Fin 3 → ℝ := ![W,W₁,W₂]
  have hF : Continuous F := ((hw.mul hf).add (hu.mul hg)).add (hv.mul hh)
  have hb : Continuous b := hF.neg
  have hEq' (s : ℝ) (hs : s ∈ Icc 0 T) : X s =
      (∫ r in (0 : ℝ)..s,b r)-(∫ r in (0 : ℝ)..s,A r*X r) := by
    rw [hEq s hs]
    change -(∫ r in (0 : ℝ)..s,A r*X r+F r) = _
    rw [intervalIntegral.integral_add (f := fun r => A r*X r)
      ((hA.mul hX).intervalIntegrable _ _) (hF.intervalIntegrable _ _),
      show b = fun r => -F r from rfl,intervalIntegral.integral_neg]
    ring
  have hWeights (i : Fin 3) : Continuous (weights i) := by fin_cases i <;> assumption
  have hCoeff₀ (i : Fin 3) : 0 ≤ coeff i := by fin_cases i <;> assumption
  have hBudgets (i : Fin 3) : (∫ r in (0 : ℝ)..T,|weights i r|) ≤ budgets i := by fin_cases i <;> assumption
  have hSrc (r : ℝ) (hr : r ∈ Icc 0 T) : |b r| ≤ ∑ i,coeff i*|weights i r| := by
    obtain ⟨hfB,hgB,hhB⟩ := hCoeff r hr
    rw [Fin.sum_univ_three]
    change |-(w r*f r+u r*g r+v r*h r)| ≤ C₀*|w r|+C₁*|u r|+C₂*|v r|
    rw [abs_neg]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    simp only [abs_mul]
    rw [mul_comm C₀,mul_comm C₁,mul_comm C₂]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfB (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hgB (abs_nonneg _))) (mul_le_mul_of_nonneg_left hhB (abs_nonneg _))
  intro s hs
  have h := abs_dampedVolterra_response_le_weighted_source hA hb hX hSign hEq' weights coeff budgets
    hWeights hCoeff₀ hBudgets hSrc s hs
  rw [Fin.sum_univ_three] at h
  exact h

end DufetelleMath.Analysis
