/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.MeasureTheory.Integral.Prod

/-! # Transport of a reference weight without global compactness

A quadratic-over-linear estimate under a coupling, followed by
integration in the observation variable. See docs/TRANSPORT_PROXY.md.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.TransportProxy

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}

/-- Quadratic duality applied at the ratio of the two means. -/
theorem mixture {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hi : Integrable (fun x => f x ^ 2 / g x) μ)
    (hp : ∀ᵐ x ∂μ, 0 < g x) (hm : 0 < ∫ x, g x ∂μ) :
    (∫ x, f x ∂μ)^2 / (∫ x, g x ∂μ) ≤ ∫ x, f x^2/g x ∂μ := by
  let t := (∫ x, f x ∂μ) / (∫ x, g x ∂μ)
  have h := integral_mono_ae ((hf.const_mul (2*t)).sub (hg.const_mul (t^2))) hi (by
    filter_upwards [hp] with x hx
    simp only [Pi.sub_apply]
    rw [le_div_iff₀ hx]
    linarith [sq_nonneg (f x-t*g x)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.const_mul _) (hg.const_mul _), integral_const_mul,
    integral_const_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold t
  field_simp
  ring

/-- A displacement cost can control the error of averaged kernels
even if their individual centers have no common bounded range. -/
theorem transport [IsProbabilityMeasure μ] [SFinite ν]
    {f g : Ω × Ξ → ℝ} {cost : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hi : Integrable (fun p => f p ^ 2 / g p) (μ.prod ν))
    (hc : Integrable cost μ)
    (hp : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 < g (x,y))
    (hm : ∀ᵐ y ∂ν, 0 < ∫ x, g (x,y) ∂μ)
    (hcost : ∀ᵐ x ∂μ, (∫ y, f (x,y)^2/g (x,y) ∂ν) ≤ a+b*cost x) :
    (∫ y, (∫ x, f (x,y) ∂μ)^2/(∫ x, g (x,y) ∂μ) ∂ν) ≤
      a+b*(∫ x, cost x ∂μ) := by
  let H := fun p : Ω × Ξ => f p^2/g p
  have hh : (∫ p, H p ∂μ.prod ν) ≤ a+b*(∫ x, cost x ∂μ) := by
    rw [integral_prod H hi]
    have h := integral_mono_ae hi.integral_prod_left
      ((integrable_const a).add (hc.const_mul b)) hcost
    simp only [Pi.add_apply,integral_add (integrable_const a) (hc.const_mul b),
      integral_const,probReal_univ,one_smul,integral_const_mul] at h
    exact h
  apply le_trans _ hh
  rw [integral_prod_symm H hi]
  refine integral_mono_of_nonneg ?_ hi.integral_prod_right ?_
  · filter_upwards [hm] with y hy
    exact div_nonneg (sq_nonneg _) hy.le
  · filter_upwards [hf.prod_left_ae,hg.prod_left_ae,hi.prod_left_ae,hp,hm]
      with y h1 h2 h3 h4 h5
    exact mixture h1 h2 h3 h4 h5

/-- The domination furnished by a local proxy survives the addition
of distant grid contributions and of a positive background density. -/
theorem retain {p q s c : ℝ} (hc : 0 < c) (hq : 0 < q) (hs : c*q ≤ s) :
    p^2/s ≤ (1/c)*(p^2/q) := by
  have hp := mul_pos hc hq
  have ht := hp.trans_le hs
  field_simp
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg p)]

/-- Convert the normalized quadratic-over-linear cost into an error. -/
theorem normalized_error {p q : Ξ → ℝ} (hp : Integrable p ν)
    (hq : Integrable q ν) (hi : Integrable (fun y => p y^2/q y) ν)
    (hpos : ∀ᵐ y ∂ν, 0 < q y) (hn : ∫ y, p y ∂ν = 1)
    (hm : ∫ y, q y ∂ν = 1) :
    (∫ y, (p y-q y)^2/q y ∂ν) = (∫ y, p y^2/q y ∂ν)-1 := by
  have he : (fun y => (p y-q y)^2/q y) =ᵐ[ν]
      fun y => p y^2/q y-2*p y+q y := by
    filter_upwards [hpos] with y hy
    field_simp
    ring
  have hs : Integrable (fun y => p y^2/q y-2*p y) ν := hi.sub (hp.const_mul _)
  rw [integral_congr_ae he,integral_add hs hq,integral_sub hi (hp.const_mul _),
    integral_const_mul,hn,hm]
  ring

end LSV.Calibration.Comparison.TransportProxy
