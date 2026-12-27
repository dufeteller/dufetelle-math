/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ConditionalGaussianMomentBudgets
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Transfer from a marked-increment source estimate to a dense
fixing-calendar price and risk bound. -/

open Set MeasureTheory Metric intervalIntegral
open scoped BigOperators Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A causal marked-increment source with an integrable time
envelope contributes one factor of the fixing mesh to the sum of
cell prices. -/
theorem norm_dense_realizedCalendar_defect_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℕ → ℝ) (n : ℕ) {δ C : ℝ} (hτ : Monotone τ) (hC : 0 ≤ C)
    (hMesh : ∀ j < n, τ (j+1)-τ j ≤ δ)
    (f : ℝ → ℝ) (g : ℕ → ℝ → E)
    (hf₀ : ∀ t, 0 ≤ f t)
    (hf : ∀ j < n, IntervalIntegrable f volume (τ j) (τ (j+1)))
    (hG : ∀ j < n, ∀ u ∈ Icc (τ j) (τ (j+1)),
      ‖g j u‖ ≤ C*(∫ v in τ j..u, f v)) :
    ‖∑ j ∈ Finset.range n, ∫ u in τ j..τ (j+1), g j u‖ ≤
      C*(∫ v in τ 0..τ n, f v)*δ := by
  refine (norm_sum_le _ _).trans ?_
  have hCell (j : ℕ) (hj : j < n) :
      ‖∫ u in τ j..τ (j+1), g j u‖ ≤ C*(∫ v in τ j..τ (j+1), f v)*δ := by
    have hOrder : τ j ≤ τ (j+1) := hτ (Nat.le_succ _)
    have hI₀ := intervalIntegral.integral_nonneg (μ := volume) hOrder (fun u _ => hf₀ u)
    have hBound : ∀ u ∈ uIoc (τ j) (τ (j+1)),
        ‖g j u‖ ≤ C*∫ v in τ j..τ (j+1), f v := by
      intro u hu
      rw [uIoc_of_le hOrder] at hu
      exact (hG j hj u (Ioc_subset_Icc_self hu)).trans (mul_le_mul_of_nonneg_left
        (integral_mono_interval le_rfl hu.1.le hu.2 (ae_of_all _ hf₀) (hf j hj)) hC)
    have hB := norm_integral_le_of_norm_le_const hBound
    rw [abs_of_nonneg (sub_nonneg.mpr hOrder)] at hB
    exact hB.trans (mul_le_mul_of_nonneg_left (hMesh j hj) (mul_nonneg hC hI₀))
  calc
    _ ≤ ∑ j ∈ Finset.range n, C*(∫ v in τ j..τ (j+1), f v)*δ :=
      Finset.sum_le_sum fun j hj => hCell j (Finset.mem_range.mp hj)
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum,sum_integral_adjacent_intervals hf]

/-- An L² time source with uniform bound H yields the V13 mesh
constant C*√T*H, where T is the total calendar length. -/
theorem norm_dense_realizedCalendar_defect_le_L2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℕ → ℝ) (n : ℕ) {δ C H : ℝ} (hτ : Monotone τ) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hMesh : ∀ j < n, τ (j+1)-τ j ≤ δ)
    (f : ℝ → ℝ) (g : ℕ → ℝ → E)
    (hfM : Measurable f) (hf₀ : ∀ t, 0 ≤ f t)
    (hf : ∀ j < n, IntervalIntegrable f volume (τ j) (τ (j+1)))
    (hf₂ : IntervalIntegrable (fun u => (f u)^2) volume (τ 0) (τ n))
    (hL2 : (∫ u in τ 0..τ n, (f u)^2) ≤ H^2)
    (hG : ∀ j < n, ∀ u ∈ Icc (τ j) (τ (j+1)),
      ‖g j u‖ ≤ C*(∫ v in τ j..u, f v)) :
    ‖∑ j ∈ Finset.range n, ∫ u in τ j..τ (j+1), g j u‖ ≤
      C*Real.sqrt (τ n-τ 0)*H*δ := by
  let ν : Measure ℝ := volume.restrict (Ioc (τ 0) (τ n))
  have hT : τ 0 ≤ τ n := hτ (Nat.zero_le n)
  have hT₀ : 0 ≤ τ n-τ 0 := sub_nonneg.mpr hT
  have hν : ν.real univ = τ n-τ 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal hT₀]
  have hI₂ : Integrable (fun u => (f u)^2) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hf₂
  have hCS := sq_integral_mul_factor_le ν hfM (measurable_const (a := (1:ℝ)))
    (ae_of_all _ fun _ => zero_le_one) (integrable_const 1) (by simpa only [mul_one] using hI₂)
  simp only [mul_one,MeasureTheory.integral_const,hν,smul_eq_mul] at hCS
  have hSq :
      (∫ v in τ 0..τ n, f v)^2 ≤ (τ n-τ 0)*H^2 := by
    rw [intervalIntegral.integral_of_le hT] at hL2 ⊢
    exact hCS.trans (mul_le_mul_of_nonneg_left hL2 hT₀)
  have hL1 : (∫ v in τ 0..τ n, f v) ≤ Real.sqrt (τ n-τ 0)*H := by
    have h := Real.le_sqrt_of_sq_le hSq
    rwa [Real.sqrt_mul hT₀,Real.sqrt_sq hH] at h
  exact (norm_dense_realizedCalendar_defect_le τ n hτ hC hMesh f g hf₀ hf hG).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 hC) hδ).trans_eq (by ring))

/-- A complex ball estimate for the payoff error bounds the
operator norm of its differential by Cauchy's estimate along
each complex line through the reference market. -/
theorem norm_dense_realizedCalendar_risk_of_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) {x : E} {D : E →L[ℂ] F} {M δ r : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hf : DiffContOnCl ℂ f (ball x r)) (hD : HasFDerivAt f D x)
    (hBound : ∀ y ∈ sphere x r, ‖f y‖ ≤ M*δ) :
    ‖D‖ ≤ M*δ/r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro e he
  let A : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  let a := fun z : ℂ => x+A z
  have hNorm (z : ℂ) : dist (a z) x = ‖z‖ := by
    rw [dist_eq_norm]
    simp [a,A,norm_smul,he]
  have hBall : MapsTo a (ball 0 r) (ball x r) := by
    intro z hz
    change dist (a z) x < r
    simpa only [hNorm,← dist_zero_right] using (show dist z 0 < r from hz)
  have hSphere : MapsTo a (sphere 0 r) (sphere x r) := by
    intro z hz
    change dist (a z) x = r
    simpa only [hNorm,← dist_zero_right] using (show dist z 0 = r from hz)
  have hA : Differentiable ℂ a := A.differentiable.const_add _
  have hDiff : DiffContOnCl ℂ (f ∘ a) (ball 0 r) := by
    refine ⟨hf.differentiableOn.comp hA.differentiableOn hBall,?_⟩
    apply hf.continuousOn.comp hA.continuous.continuousOn
    exact hBall.closure hA.continuous
  have hD' : HasDerivAt (f ∘ a) (D e) 0 := by
    have ha' : HasDerivAt a e 0 := by
      have h := (A.hasFDerivAt (x := (0:ℂ))).hasDerivAt.const_add x
      simpa only [a,A,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using h
    have hDx : HasFDerivAt f D (a 0) := by simpa [a] using hD
    exact hDx.comp_hasDerivAt 0 ha'
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hDiff (fun z hz => hBound (a z) (hSphere hz))
  rwa [hD'.deriv] at h

end DufetelleMath.MathematicalFinance
