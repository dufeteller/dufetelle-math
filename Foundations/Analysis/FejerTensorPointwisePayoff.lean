/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FejerPointwisePayoff
import Mathlib.MeasureTheory.Integral.Prod

/-! Product Fejér kernels approximate payoffs continuous at a fixing pair. -/

open AddCircle Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.Analysis

variable {T S : ℝ} [Fact (0 < T)] [Fact (0 < S)]

local notation "P" => AddCircle T × AddCircle S
local notation "λp" => Measure.prod (haarAddCircle (T := T)) (haarAddCircle (T := S))

/-- The probability-normalized product kernel for two fixing coordinates. -/
noncomputable def addCircleTensorFejerKernel (N : ℕ) (u : P) : ℝ :=
  addCircleFejerKernel N u.1*addCircleFejerKernel N u.2

/-- Convolution of a bounded Borel payoff with the two-coordinate kernel. -/
noncomputable def addCircleTensorFejerMean (N : ℕ) (f : P → ℂ) (x : P) : ℂ :=
  ∫ u, addCircleTensorFejerKernel N u • f (x-u) ∂λp

omit [Fact (0 < T)] [Fact (0 < S)] in
/-- Both one-coordinate kernels are nonnegative. -/
theorem addCircleTensorFejerKernel_nonneg (N : ℕ) (u : P) : 0 ≤ addCircleTensorFejerKernel N u :=
  mul_nonneg (addCircleFejerKernel_nonneg N u.1) (addCircleFejerKernel_nonneg N u.2)

omit [Fact (0 < T)] [Fact (0 < S)] in
/-- The product kernel is continuous on the compact pair of circles. -/
theorem continuous_addCircleTensorFejerKernel (N : ℕ) : Continuous (addCircleTensorFejerKernel (T := T) (S := S) N) :=
  ((continuous_addCircleFejerKernel N).comp continuous_fst).mul ((continuous_addCircleFejerKernel N).comp continuous_snd)

/-- The two-coordinate kernel integrates to one under normalized product Haar. -/
theorem integral_addCircleTensorFejerKernel (N : ℕ) (hN : 0 < N) :
    (∫ u : P, addCircleTensorFejerKernel N u ∂λp) = 1 := by
  change (∫ u : P, addCircleFejerKernel N u.1*addCircleFejerKernel N u.2 ∂λp) = 1
  rw [integral_prod_mul,integral_addCircleFejerKernel N hN,integral_addCircleFejerKernel N hN,one_mul]

private theorem integrable_tensorFejer_smul (N : ℕ) {g : P → ℂ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ u, ‖g u‖ ≤ B) :
    Integrable (fun u => addCircleTensorFejerKernel N u • g u) λp := by
  have hK := continuous_addCircleTensorFejerKernel (T := T) (S := S) N
  have hI : Integrable (fun u : P => addCircleTensorFejerKernel N u*B) λp :=
    (hK.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hI.mono' (hK.measurable.smul hg).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_smul,Real.norm_of_nonneg (addCircleTensorFejerKernel_nonneg N u)]
  exact mul_le_mul_of_nonneg_left (hB u) (addCircleTensorFejerKernel_nonneg N u)

/-- The convolution converges at every joint continuity point of a bounded
measurable two-fixing payoff. -/
theorem tendsto_addCircleTensorFejerMean {f : P → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) {x : P} (hx : ContinuousAt f x) :
    Tendsto (fun N => addCircleTensorFejerMean N f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let g (u : P) := f (x-u)-f x
  have hSub : Continuous (fun u : P => x-u) := continuous_const.sub continuous_id
  have hg : Measurable g := (hf.comp hSub.measurable).sub measurable_const
  have hBG (u : P) : ‖g u‖ ≤ 2*B := (norm_sub_le _ _).trans (by linarith [hB (x-u),hB x])
  have hg0 : Tendsto (fun u => ‖g u‖) (𝓝 0) (𝓝 0) := by
    have hAt : Tendsto (fun u : P => x-u) (𝓝 0) (𝓝 (x-0)) := hSub.continuousAt
    have h : Tendsto (fun u : P => x-u) (𝓝 0) (𝓝 x) := by simpa only [sub_zero] using hAt
    have hfAt : Tendsto f (𝓝 x) (𝓝 (f x)) := hx
    simpa only [g,Function.comp_apply,sub_self,norm_zero] using ((hfAt.comp h).sub_const (f x)).norm
  have hSmall : {u : P | ‖g u‖ < ε/2} ∈ 𝓝 ((0 : AddCircle T),(0 : AddCircle S)) :=
    hg0.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hSmall
  obtain ⟨U',hUU',hUo,h0U⟩ := mem_nhds_iff.mp hU
  obtain ⟨V',hVV',hVo,h0V⟩ := mem_nhds_iff.mp hV
  obtain ⟨δ,hδ,hSepU⟩ := exists_fourier_sep_of_isOpen hUo h0U
  obtain ⟨η,hη,hSepV⟩ := exists_fourier_sep_of_isOpen hVo h0V
  let C := (8*B)/δ^2
  let D := (8*B)/η^2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) hB0) (sq_nonneg _)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) hB0) (sq_nonneg _)
  have hLim : Tendsto (fun N : ℕ => C/(N : ℝ)+D/(N : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat C).add
      (tendsto_const_div_atTop_nhds_zero_nat D)
  have hEv : ∀ᶠ N : ℕ in atTop, C/(N : ℝ)+D/(N : ℝ) < ε/2 := hLim.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hEv.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨n,fun N hN => ?_⟩
  have hN0 : 0 < N := (hn N hN).2
  let K := @addCircleTensorFejerKernel T S N
  let L (u : P) := addCircleFejerKernel N u.1
  let R (u : P) := addCircleFejerKernel N u.2
  have hBound (u : P) : ‖K u • g u‖ ≤ (ε/2)*K u + (C/(N : ℝ))*R u + (D/(N : ℝ))*L u := by
    have hK := addCircleTensorFejerKernel_nonneg N u
    have hL : 0 ≤ L u := addCircleFejerKernel_nonneg N u.1
    have hR : 0 ≤ R u := addCircleFejerKernel_nonneg N u.2
    have hCR := mul_nonneg (div_nonneg hC (Nat.cast_nonneg N)) hR
    have hDL := mul_nonneg (div_nonneg hD (Nat.cast_nonneg N)) hL
    rw [norm_smul,Real.norm_of_nonneg hK]
    by_cases hInU : u.1 ∈ U'
    · by_cases hInV : u.2 ∈ V'
      · have hDu : ‖g u‖ < ε/2 := hUV ⟨hUU' hInU,hVV' hInV⟩
        exact ((mul_le_mul_of_nonneg_left hDu.le hK).trans_eq (mul_comm _ _)).trans
          ((le_add_of_nonneg_right hCR).trans (le_add_of_nonneg_right hDL))
      · have hRu : R u ≤ 4/((N : ℝ)*η^2) := addCircleFejerKernel_le_of_sep N hN0 _ hη (hSepV _ hInV)
        have hRB : R u*‖g u‖ ≤ D/(N : ℝ) := by
          calc
            _ ≤ (4/((N : ℝ)*η^2))*(2*B) := mul_le_mul hRu (hBG u) (norm_nonneg _) (by positivity)
            _ = _ := by unfold D; field_simp [hη.ne']; ring
        have hProd : K u*‖g u‖ ≤ (D/(N : ℝ))*L u := by
          change (L u*R u)*‖g u‖ ≤ _
          rw [mul_assoc,mul_comm (D/(N : ℝ)) (L u)]
          exact mul_le_mul_of_nonneg_left hRB hL
        exact hProd.trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg (half_pos hε).le hK) hCR))
    · have hLu : L u ≤ 4/((N : ℝ)*δ^2) := addCircleFejerKernel_le_of_sep N hN0 _ hδ (hSepU _ hInU)
      have hLB : L u*‖g u‖ ≤ C/(N : ℝ) := by
        calc
          _ ≤ (4/((N : ℝ)*δ^2))*(2*B) := mul_le_mul hLu (hBG u) (norm_nonneg _) (by positivity)
          _ = _ := by unfold C; field_simp [hδ.ne']; ring
      have hProd : K u*‖g u‖ ≤ (C/(N : ℝ))*R u := by
        change (L u*R u)*‖g u‖ ≤ _
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hLB hR
      exact hProd.trans ((le_add_of_nonneg_left (mul_nonneg (half_pos hε).le hK)).trans (le_add_of_nonneg_right hDL))
  have hKc : Continuous K := continuous_addCircleTensorFejerKernel N
  have hKi : Integrable K λp := hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLic : Continuous L := (continuous_addCircleFejerKernel N).comp continuous_fst
  have hRic : Continuous R := (continuous_addCircleFejerKernel N).comp continuous_snd
  have hLi : Integrable L λp := hLic.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRi : Integrable R λp := hRic.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : Integrable (fun u => K u • g u) λp := integrable_tensorFejer_smul N hg hBG
  have hFi : Integrable (fun u => K u • f (x-u)) λp := integrable_tensorFejer_smul N (hf.comp hSub.measurable) (fun u => hB (x-u))
  have hConst : (∫ u, K u • f x ∂λp) = f x := by
    rw [integral_smul_const,integral_addCircleTensorFejerKernel N hN0,one_smul]
  have hEq : addCircleTensorFejerMean N f x-f x = ∫ u, K u • g u ∂λp := by
    simp only [g,smul_sub,integral_sub hFi (hKi.smul_const (f x)), hConst, addCircleTensorFejerMean,K]
  have hL1 : (∫ u, L u ∂λp) = 1 := by
    change (∫ u : P, addCircleFejerKernel N u.1 ∂λp) = 1
    rw [integral_fun_fst,probReal_univ,one_smul,integral_addCircleFejerKernel N hN0]
  have hR1 : (∫ u, R u ∂λp) = 1 := by
    change (∫ u : P, addCircleFejerKernel N u.2 ∂λp) = 1
    rw [integral_fun_snd,probReal_univ,one_smul,integral_addCircleFejerKernel N hN0]
  let ub (u : P) := (ε/2)*K u + (C/(N : ℝ))*R u + (D/(N : ℝ))*L u
  have hUb : Integrable ub λp := ((hKi.const_mul (ε/2)).add (hRi.const_mul (C/(N : ℝ)))).add (hLi.const_mul (D/(N : ℝ)))
  have hRight : (∫ u, ub u ∂λp) = ε/2+C/(N : ℝ)+D/(N : ℝ) := by
    have hK1 : (∫ u, K u ∂λp) = 1 := integral_addCircleTensorFejerKernel N hN0
    calc
      _ = (∫ u, (ε/2)*K u+(C/(N : ℝ))*R u ∂λp)+(∫ u, (D/(N : ℝ))*L u ∂λp) :=
        integral_add ((hKi.const_mul (ε/2)).add (hRi.const_mul (C/(N : ℝ)))) (hLi.const_mul (D/(N : ℝ)))
      _ = ((∫ u, (ε/2)*K u ∂λp)+(∫ u, (C/(N : ℝ))*R u ∂λp))+(∫ u, (D/(N : ℝ))*L u ∂λp) :=
        congrArg (fun y : ℝ => y+(∫ u, (D/(N : ℝ))*L u ∂λp))
          (integral_add (hKi.const_mul (ε/2)) (hRi.const_mul (C/(N : ℝ))))
      _ = _ := by rw [integral_const_mul,integral_const_mul,integral_const_mul,hK1,hL1,hR1]; simp only [mul_one]
  rw [dist_eq_norm,hEq]
  calc
    _ ≤ ∫ u, ‖K u • g u‖ ∂λp := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono hGi.norm hUb hBound
    _ = _ := hRight
    _ < ε := by linarith [(hn N hN).1]

end DufetelleMath.Analysis
