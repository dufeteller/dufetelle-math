/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Fréchet derivative and quadratic remainder of the negative-part energy in a real (L^2) pivot. -/

open Asymptotics Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

private theorem negativePartEnergy_scalar_remainder (a b : ℝ) :
    0 ≤ (max (-(a+b)) 0)^2/2 - (max (-a) 0)^2/2 + max (-a) 0*b ∧
    (max (-(a+b)) 0)^2/2 - (max (-a) 0)^2/2 + max (-a) 0*b ≤ b^2/2 := by
  by_cases ha : 0 ≤ a <;> by_cases hab : 0 ≤ a+b
  · rw [max_eq_right (by linarith : -(a+b) ≤ 0),max_eq_right (neg_nonpos.mpr ha)]
    constructor <;> nlinarith [sq_nonneg b]
  · have hb : b ≤ a+b := by linarith
    have hc : 0 ≤ -(a+b) := by linarith
    have hsq := pow_le_pow_left₀ hc (by linarith : -(a+b) ≤ -b) 2
    rw [max_eq_left hc,max_eq_right (neg_nonpos.mpr ha)]
    constructor <;> nlinarith [sq_nonneg (a+b)]
  · rw [max_eq_right (by linarith : -(a+b) ≤ 0),max_eq_left (by linarith : 0 ≤ -a)]
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ -a) hab,sq_nonneg a]
    · nlinarith [sq_nonneg (a+b)]
  · rw [max_eq_left (by linarith : 0 ≤ -(a+b)),max_eq_left (by linarith : 0 ≤ -a)]
    constructor <;> nlinarith [sq_nonneg b]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

local notation "H" => Lp ℝ 2 μ

/-- The negative-part energy in the pivot, normalized by one half. -/
noncomputable def negativePartEnergy (f : H) : ℝ := ‖Lp.negPart f‖^2/2

private theorem integral_lp_square (v : H) : (∫ x, v x ^ 2 ∂μ) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply,pow_two]

/-- Convex first-order bounds for negative-part energy, with a quadratic remainder. -/
theorem negativePartEnergy_remainder (u h : H) :
    0 ≤ negativePartEnergy (u+h)-negativePartEnergy u+inner ℝ (Lp.negPart u) h ∧
    negativePartEnergy (u+h)-negativePartEnergy u+inner ℝ (Lp.negPart u) h ≤ ‖h‖^2/2 := by
  let f (x : α) := (Lp.negPart (u+h) x)^2/2 - (Lp.negPart u x)^2/2 + Lp.negPart u x * h x
  let g (x : α) := (h x)^2/2
  have intSquare (v : H) : Integrable (fun x => (v x)^2/2) μ := (Lp.memLp v).integrable_sq.div_const _
  have intProd : Integrable (fun x => Lp.negPart u x*h x) μ := by
    simpa only [Real.inner_apply,mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (Lp.negPart u) h
  have hf : Integrable f μ := ((intSquare (Lp.negPart (u+h))).sub (intSquare (Lp.negPart u))).add intProd
  have hg : Integrable g μ := intSquare h
  have hs : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ g x := by
    filter_upwards [Lp.coeFn_add u h,Lp.coeFn_negPart_eq_max u,Lp.coeFn_negPart_eq_max (u+h)] with x hadd hu huz
    simpa only [f,g,hu,huz,hadd,Pi.add_apply] using negativePartEnergy_scalar_remainder (u x) (h x)
  have heq : (∫ x, f x ∂μ) =
      negativePartEnergy (u+h)-negativePartEnergy u+inner ℝ (Lp.negPart u) h := by
    unfold f negativePartEnergy
    have intSub : Integrable
        (fun x => (Lp.negPart (u+h) x)^2/2 - (Lp.negPart u x)^2/2) μ :=
      (intSquare (Lp.negPart (u+h))).sub (intSquare (Lp.negPart u))
    rw [integral_add intSub intProd,integral_sub (intSquare (Lp.negPart (u+h))) (intSquare (Lp.negPart u))]
    simp only [integral_div,integral_lp_square,MeasureTheory.L2.inner_def,Real.inner_apply,mul_comm]
  rw [← heq]
  refine ⟨integral_nonneg_of_ae (hs.mono fun _ hx => hx.1),?_⟩
  have hm := integral_mono_ae hf hg (hs.mono fun _ hx => hx.2)
  simpa only [g,integral_div,integral_lp_square] using hm

/-- The Hilbert gradient of the negative-part energy is the negative of the negative part. -/
theorem hasFDerivAt_negativePartEnergy (u : H) :
    HasFDerivAt negativePartEnergy (-innerSL ℝ (Lp.negPart u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : H => negativePartEnergy (u+h)-negativePartEnergy u-(-innerSL ℝ (Lp.negPart u)) h)
      =O[𝓝 0] (fun h : H => ‖h‖^2) := by
    refine IsBigO.of_bound (1/2) (Eventually.of_forall fun h => ?_)
    have hr := negativePartEnergy_remainder u h
    simp only [neg_apply,innerSL_apply_apply,sub_neg_eq_add,Real.norm_of_nonneg hr.1,
      Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    linarith [hr.2]
  exact hO.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

end DufetelleMath.Analysis
