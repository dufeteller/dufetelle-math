/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! L² kernels on finite measure horizons and their transposed integral pairing. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MeasureTheory

private theorem inner_toLp_eq_integral_mul {ι : Type*} [MeasurableSpace ι]
    {ν : Measure ι} {f g : ι → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ t,f t*g t ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ht hs
  rw [ht,hs,Real.inner_apply,mul_comm]

private theorem integral_sq_eq_norm_toLp_sq {ι : Type*} [MeasurableSpace ι]
    {ν : Measure ι} {f : ι → ℝ} (hf : MemLp f 2 ν) :
    (∫ t,(f t)^2 ∂ν) = ‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_toLp_eq_integral_mul]
  simp only [pow_two]

/-- A measurable kernel with uniformly bounded square-integrable rows on a
finite measure space is square-integrable on the product. -/
theorem memLp_two_prod_of_uniform_rows {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure β} [SFinite ν]
    {R : α × β → ℝ} (hR : Measurable R) {K : ℝ}
    (hRow : ∀ t, MemLp (fun s => R (t,s)) 2 ν ∧ eLpNorm (fun s => R (t,s)) 2 ν ≤ ENNReal.ofReal K) :
    MemLp R 2 (μ.prod ν) := by
  have hMeas : Measurable (fun z => (R z)^2) := hR.pow_const 2
  refine (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr
    ((integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun t => (hRow t).1.integrable_sq),?_⟩)
  refine (integrable_const ((max K 0)^2)).mono' hMeas.aestronglyMeasurable.norm.integral_prod_right' ?_
  refine ae_of_all _ (fun t => ?_)
  have hEq : (∫ s, ‖(R (t,s))^2‖ ∂ν) = ∫ s, (R (t,s))^2 ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ (fun s => Real.norm_of_nonneg (sq_nonneg (R (t,s))))
  have hNorm : ‖(hRow t).1.toLp (fun s => R (t,s))‖ ≤ max K 0 := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRow t).2).trans_eq ENNReal.toReal_ofReal'
  rw [hEq,Real.norm_of_nonneg (integral_nonneg (fun s => sq_nonneg (R (t,s)))),
    integral_sq_eq_norm_toLp_sq (hRow t).1]
  exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2

/-- The transpose of a square-integrable kernel maps L² into L², and
interchanging the two integrals gives its adjoint pairing. -/
theorem squareIntegrable_kernel_transpose
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {ν : Measure β} [SFinite ν]
    {R : α × β → ℝ} (hR : MemLp R 2 (μ.prod ν)) {f : α → ℝ} (hf : MemLp f 2 μ) :
    let Rf := fun s => ∫ t,R (t,s)*f t ∂μ
    MemLp Rf 2 ν ∧ ∀ {g : β → ℝ}, MemLp g 2 ν →
      (∫ t,(∫ s,R (t,s)*g s ∂ν)*f t ∂μ) = ∫ s,g s*Rf s ∂ν := by
  intro Rf
  have hRSq := hR.integrable_sq
  have hRfMeas : AEStronglyMeasurable Rf ν :=
    (hR.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).prod_swap.integral_prod_right'
  have hROuter : Integrable (fun s => ∫ t, (R (t,s))^2 ∂μ) ν := hRSq.integral_prod_right
  have hRF : MemLp Rf 2 ν := by
    apply (memLp_two_iff_integrable_sq hRfMeas).mpr
    refine (hROuter.mul_const (‖hf.toLp f‖^2)).mono' (hRfMeas.pow 2) ?_
    filter_upwards [hRSq.prod_left_ae,hR.aestronglyMeasurable.prodMk_right] with s hs hsm
    have hS := (memLp_two_iff_integrable_sq hsm).mpr hs
    have hCS := abs_real_inner_le_norm (hS.toLp _) (hf.toLp f)
    rw [inner_toLp_eq_integral_mul hS hf] at hCS
    change |Rf s| ≤ _ at hCS
    rw [Real.norm_of_nonneg (sq_nonneg _),integral_sq_eq_norm_toLp_sq hS,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hCS 2
  refine ⟨hRF,?_⟩
  intro g hg
  let G := fun z : α × β => f z.1*g z.2
  have hG : MemLp G 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
    change Integrable (fun z : α × β => (f z.1*g z.2)^2) (μ.prod ν)
    simpa only [mul_pow] using hf.integrable_sq.mul_prod hg.integrable_sq
  have hI := hR.integrable_mul hG
  calc
    _ = ∫ t,∫ s,R (t,s)*G (t,s) ∂ν ∂μ := by
      congr 1
      funext t
      rw [← integral_mul_const]
      congr 1
      funext s
      dsimp only [G]
      ring
    _ = ∫ s,∫ t,R (t,s)*G (t,s) ∂μ ∂ν := integral_integral_swap hI
    _ = _ := by
      congr 1
      funext s
      rw [show Rf s = _ from rfl,← integral_const_mul]
      congr 1
      funext t
      dsimp only [G]
      ring

end DufetelleMath.MeasureTheory
