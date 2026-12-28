/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FejerKernelBudget
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fejér approximation at continuity points of bounded Borel payoffs. -/

open AddCircle Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.Analysis

variable {T : ℝ} [Fact (0 < T)]

/-- Convolution with the nonnegative normalized Fejér kernel. -/
noncomputable def addCircleFejerMean (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∫ u, addCircleFejerKernel N u • f (x-u) ∂haarAddCircle

omit [Fact (0 < T)] in
/-- The kernel is continuous, including at the origin. -/
theorem continuous_addCircleFejerKernel (N : ℕ) :
    Continuous (addCircleFejerKernel (T := T) N) := by
  unfold addCircleFejerKernel
  have hSum : Continuous (fun x : AddCircle T => ∑ k ∈ Finset.range N, fourier (k : ℤ) x) :=
    continuous_finsetSum (Finset.range N) (fun k _ => (fourier (k : ℤ)).continuous)
  exact (hSum.norm.pow 2).div_const (N : ℝ)

/-- The fundamental character stays uniformly separated from one outside
an open neighborhood of the origin. -/
theorem exists_fourier_sep_of_isOpen {U : Set (AddCircle T)} (hU : IsOpen U)
    (h0 : 0 ∈ U) : ∃ δ > 0, ∀ u ∉ U, δ ≤ ‖fourier 1 u-1‖ := by
  by_cases hn : Uᶜ.Nonempty
  · let D (u : AddCircle T) := ‖fourier 1 u-1‖
    have hD : Continuous D := ((fourier 1).continuous.sub continuous_const).norm
    obtain ⟨v,hv,hMin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hn hD.continuousOn
    refine ⟨D v,lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_),fun u hu => hMin hu⟩
    intro hZ
    have hC : fourier 1 v = 1 := sub_eq_zero.mp (norm_eq_zero.mp hZ)
    have hC' : (toCircle v : ℂ) = toCircle (0 : AddCircle T) :=
      (fourier_one (x := v)).symm.trans (hC.trans (fourier_zero' (T := T)).symm)
    exact hv ((injective_toCircle (Fact.out : 0 < T).ne' (Subtype.coe_injective hC')) ▸ h0)
  · exact ⟨1,zero_lt_one,fun u hu => (hn ⟨u,hu⟩).elim⟩

private theorem integrable_fejer_smul (N : ℕ) {g : AddCircle T → ℂ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ u, ‖g u‖ ≤ B) :
    Integrable (fun u => addCircleFejerKernel N u • g u) haarAddCircle := by
  have hK := continuous_addCircleFejerKernel (T := T) N
  have hBInt : Integrable (fun u : AddCircle T => addCircleFejerKernel N u * B) haarAddCircle :=
    (hK.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hBInt.mono' (hK.measurable.smul hg).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_smul,Real.norm_of_nonneg (addCircleFejerKernel_nonneg N u)]
  exact mul_le_mul_of_nonneg_left (hB u) (addCircleFejerKernel_nonneg N u)

/-- A positive Haar-normalized Fejér kernel concentrates at the origin.
Consequently the convolutions converge at every continuity point of a bounded
measurable payoff, including payoffs with jumps elsewhere. -/
theorem tendsto_addCircleFejerMean {f : AddCircle T → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) {x : AddCircle T} (hx : ContinuousAt f x) :
    Tendsto (fun N => addCircleFejerMean N f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let g (u : AddCircle T) := f (x-u)-f x
  have hg : Measurable g := (hf.comp (continuous_const.sub continuous_id).measurable).sub measurable_const
  have hBG (u : AddCircle T) : ‖g u‖ ≤ 2*B := (norm_sub_le _ _).trans (by linarith [hB (x-u),hB x])
  have hg0 : Tendsto (fun u => ‖g u‖) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun u : AddCircle T => x-u) (𝓝 0) (𝓝 x) := by
      have hCont : Continuous (fun u : AddCircle T => x-u) := continuous_const.sub continuous_id
      have hAt : Tendsto (fun u : AddCircle T => x-u) (𝓝 0) (𝓝 (x-0)) := hCont.continuousAt
      simpa only [sub_zero] using hAt
    have hStart : Tendsto f (𝓝 x) (𝓝 (f x)) := hx
    simpa only [g,Function.comp_apply,sub_self,norm_zero] using ((hStart.comp h).sub_const (f x)).norm
  have hSmall : {u : AddCircle T | ‖g u‖ < ε/2} ∈ 𝓝 0 :=
    hg0.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨U,hUG,hU,h0⟩ := mem_nhds_iff.mp hSmall
  obtain ⟨δ,hδ,hSep⟩ := exists_fourier_sep_of_isOpen hU h0
  let C := (8*B)/δ^2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hB x))) (sq_nonneg _)
  have hLim : Tendsto (fun N : ℕ => C/(N : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  have hEv : ∀ᶠ N : ℕ in atTop, C/(N : ℝ) < ε/2 := hLim.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hEv.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨n,fun N hN => ?_⟩
  have hN0 : 0 < N := (hn N hN).2
  have hSafe (u : AddCircle T) :
      ‖addCircleFejerKernel N u • g u‖ ≤ (ε/2)*addCircleFejerKernel N u+C/(N : ℝ) := by
    have hK := addCircleFejerKernel_nonneg N u
    rw [norm_smul,Real.norm_of_nonneg hK]
    by_cases hIn : u ∈ U
    · have hDu : ‖g u‖ < ε/2 := hUG hIn
      simpa only [mul_comm (addCircleFejerKernel N u) (ε/2)] using (mul_le_mul_of_nonneg_left hDu.le hK).trans
        (le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg N)))
    · have hDu := addCircleFejerKernel_le_of_sep N hN0 u hδ (hSep u hIn)
      calc
        _ ≤ (4/((N : ℝ)*δ^2))*(2*B) := mul_le_mul hDu (hBG u) (norm_nonneg _) (by positivity)
        _ = C/(N : ℝ) := by unfold C; field_simp [hδ.ne']; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (half_pos hε).le hK)
  let K := @addCircleFejerKernel T N
  have hKc : Continuous K := continuous_addCircleFejerKernel N
  have hKi : Integrable K haarAddCircle :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : Integrable (fun u => K u • g u) haarAddCircle := integrable_fejer_smul N hg hBG
  have hFi : Integrable (fun u => K u • f (x-u)) haarAddCircle :=
    integrable_fejer_smul N (hf.comp (continuous_const.sub continuous_id).measurable) (fun u => hB (x-u))
  have hConst : (∫ u, K u • f x ∂haarAddCircle) = f x := by
    rw [integral_smul_const,integral_addCircleFejerKernel N hN0,one_smul]
  have hEq : addCircleFejerMean N f x-f x = ∫ u, K u • g u ∂haarAddCircle := by
    simp only [g,smul_sub,integral_sub hFi (hKi.smul_const (f x)), hConst, addCircleFejerMean,K]
  have hRight : (∫ u, (ε/2)*K u+C/(N : ℝ) ∂haarAddCircle) = ε/2+C/(N : ℝ) := by
    rw [integral_add (hKi.const_mul (ε/2)) (integrable_const _),integral_const_mul,
      integral_addCircleFejerKernel N hN0,mul_one,integral_const,probReal_univ,one_smul]
  rw [dist_eq_norm,hEq]
  calc
    _ ≤ ∫ u, ‖K u • g u‖ ∂haarAddCircle := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono hGi.norm ((hKi.const_mul (ε/2)).add (integrable_const _)) hSafe
    _ = _ := hRight
    _ < ε := by linarith [(hn N hN).1]

end DufetelleMath.Analysis
