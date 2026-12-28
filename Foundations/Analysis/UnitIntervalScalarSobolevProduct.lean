/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UnitIntervalPrimitiveBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.L2Space

/-! Tame scalar Sobolev multiplication on unit price bands. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

private theorem sqrt_integral_sq_eq_norm_toLp {f : ℝ → ℝ} (a : ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioc a (a+1)))) :
    Real.sqrt (∫ x in a..(a+1), ‖f x‖^2) = ‖hf.toLp f‖ := by
  let u := hf.toLp f
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1),← Real.sqrt_sq (norm_nonneg u),← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  exact hf.coeFn_toLp.mono fun x hx => by
    change ‖f x‖^2 = ⟪u x,u x⟫_ℝ
    rw [real_inner_self_eq_norm_sq,hx]

/-- The absolutely continuous scalar trace on a unit band has sup norm
at most the sum of its unweighted value and derivative norms. -/
theorem norm_le_Lp_of_unit_intervalAC (f : ℝ → ℝ) (a x : ℝ)
    (hx : x ∈ Icc a (a+1)) (hAC : AbsolutelyContinuousOnInterval f a (a+1))
    (hf : MemLp f 2 (volume.restrict (Ioc a (a+1))))
    (hD : MemLp (deriv f) 2 (volume.restrict (Ioc a (a+1)))) :
    ‖f x‖ ≤ ‖hf.toLp f‖+‖hD.toLp (deriv f)‖ := by
  have hP (t : ℝ) (ht : t ∈ Icc a (a+1)) : f t = f a+∫ s in a..t, deriv f s := by
    have hsub : uIcc a t ⊆ uIcc a (a+1) := by
      rw [uIcc_of_le ht.1,uIcc_of_le (by linarith : a ≤ a+1)]
      exact Icc_subset_Icc_right ht.2
    rw [(hAC.mono hsub).integral_deriv_eq_sub]
    ring
  have h := norm_le_L2_of_unit_intervalPrimitive f (deriv f) a x hx hP hf hD
  rwa [sqrt_integral_sq_eq_norm_toLp a hf,sqrt_integral_sq_eq_norm_toLp a hD] at h

/-- For two scalar Sobolev functions on a unit band, the product and its
actual derivative inherit a product bound in the summed square norms. -/
theorem exists_unit_intervalAC_mul_memLp (f g : ℝ → ℝ) (a : ℝ)
    (hf : AbsolutelyContinuousOnInterval f a (a+1)) (hg : AbsolutelyContinuousOnInterval g a (a+1))
    (hf₂ : MemLp f 2 (volume.restrict (Ioc a (a+1)))) (hg₂ : MemLp g 2 (volume.restrict (Ioc a (a+1))))
    (hDf : MemLp (deriv f) 2 (volume.restrict (Ioc a (a+1)))) (hDg : MemLp (deriv g) 2 (volume.restrict (Ioc a (a+1)))) :
    let μ := volume.restrict (Ioc a (a+1))
    let F := ‖hf₂.toLp f‖+‖hDf.toLp (deriv f)‖
    let G := ‖hg₂.toLp g‖+‖hDg.toLp (deriv g)‖
    ∃ (h₀ : MemLp (f*g) 2 μ) (h₁ : MemLp (deriv (f*g)) 2 μ),
      ‖h₀.toLp (f*g)‖+‖h₁.toLp (deriv (f*g))‖ ≤ 2*F*G := by
  intro μ F G
  have hF : 0 ≤ F := by positivity
  have hG : 0 ≤ G := by positivity
  have hRangeF : ∀ᵐ x ∂μ, ‖f x‖ ≤ F := (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    norm_le_Lp_of_unit_intervalAC f a x ⟨hx.1.le,hx.2⟩ hf hf₂ hDf
  have hRangeG : ∀ᵐ x ∂μ, ‖g x‖ ≤ G := (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    norm_le_Lp_of_unit_intervalAC g a x ⟨hx.1.le,hx.2⟩ hg hg₂ hDg
  have hfun (u v : ℝ → ℝ) (k : ℝ) (hv : MemLp v 2 μ) (hu : AEStronglyMeasurable u μ)
      (hR : ∀ᵐ x ∂μ, ‖u x‖ ≤ k) : ∃ h : MemLp (u*v) 2 μ, ‖h.toLp (u*v)‖ ≤ k*‖hv.toLp v‖ := by
    have hb : ∀ᵐ x ∂μ, ‖(u*v) x‖ ≤ k*‖v x‖ := hR.mono fun x hx => by
      change ‖u x*v x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hp : MemLp (u*v) 2 μ := hv.of_le_mul (hu.mul hv.aestronglyMeasurable) hb
    refine ⟨hp,?_⟩
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hb,hp.coeFn_toLp,hv.coeFn_toLp] with x h₀ h₁ h₂
    rw [h₁,h₂]
    exact h₀
  obtain ⟨h₀,hn₀⟩ := hfun f g F hg₂ hf₂.aestronglyMeasurable hRangeF
  obtain ⟨hL,hnL⟩ := hfun g (deriv f) G hDf hg₂.aestronglyMeasurable hRangeG
  obtain ⟨hR,hnR⟩ := hfun f (deriv g) F hDg hf₂.aestronglyMeasurable hRangeF
  have hSum := hL.add hR
  have he : deriv (f*g) =ᵐ[μ] (g*deriv f)+(f*deriv g) := by
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt,ae_restrict_of_ae hg.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioc] with x hf' hg' hx
    have hx' : x ∈ uIcc a (a+1) := uIoc_subset_uIcc (by simpa only [uIoc_of_le (by linarith : a ≤ a+1)] using hx)
    have hp := ((hf' hx').hasDerivAt.mul (hg' hx').hasDerivAt).deriv
    simpa only [Pi.mul_apply,Pi.add_apply,mul_comm (g x)] using hp
  have h₁ := (memLp_congr_ae he).mpr hSum
  have hEq : h₁.toLp (deriv (f*g)) = hL.toLp (g*deriv f)+hR.toLp (f*deriv g) := by
    apply Lp.ext
    filter_upwards [h₁.coeFn_toLp,hL.coeFn_toLp,hR.coeFn_toLp,Lp.coeFn_add (hL.toLp _) (hR.toLp _),he]
      with x ha hb hc hs hx
    rw [ha,hs,Pi.add_apply,hb,hc,hx]
    rfl
  refine ⟨h₀,h₁,?_⟩
  rw [hEq]
  calc
    _ ≤ F*‖hg₂.toLp g‖+(G*‖hDf.toLp (deriv f)‖+F*‖hDg.toLp (deriv g)‖) :=
      add_le_add hn₀ ((norm_add_le _ _).trans (add_le_add hnL hnR))
    _ = F*G+G*‖hDf.toLp (deriv f)‖ := by dsimp only [F,G]; ring
    _ ≤ F*G+G*F := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg (hf₂.toLp f))) hG)
    _ = _ := by ring

end DufetelleMath.Analysis
