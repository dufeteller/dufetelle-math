/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-! Differentiation of a time-dependent exponential tilt with an
integrable first moment in the nonnegative factor variable. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

private theorem tilt_derivative (R L y x t : ℝ) :
    HasDerivAt (fun s => x * Real.exp ((-(R-L*s)/2)*y))
      (L/2 * ((y*x)*Real.exp ((-(R-L*t)/2)*y))) t := by
  have hd := (((((hasDerivAt_id' t).const_mul L).const_sub R).neg.div_const 2).mul_const y).exp
  convert hd.const_mul x using 1
  simp only [Pi.neg_apply]
  ring

theorem hasDerivAt_tiltedIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (y f : X → ℝ) (hy : Measurable y) (hp : ∀ᵐ z ∂μ, 0 ≤ y z)
    (hf : Integrable f μ) (hg : Integrable (fun z => y z * f z) μ)
    (R L t : ℝ) (ht : 0 < R-L*t) :
    HasDerivAt (fun s => ∫ z, f z * Real.exp ((-(R-L*s)/2)*y z) ∂μ)
      (L/2 * ∫ z, (y z*f z)*Real.exp ((-(R-L*t)/2)*y z) ∂μ) t := by
  let I := {s : ℝ | 0 < R-L*s}
  have hn : I ∈ 𝓝 t :=
    (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds ht
  let e (s : ℝ) (z : X) := Real.exp ((-(R-L*s)/2)*y z)
  have he (s : ℝ) : AEStronglyMeasurable (e s) μ :=
    ((measurable_const.mul hy).exp).aestronglyMeasurable
  have hb (s : ℝ) (hs : s ∈ I) (z : X) (hz : 0 ≤ y z) : ‖e s z‖ ≤ 1 := by
    change 0 < R-L*s at hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz)
  let F (s : ℝ) (z : X) := f z * e s z
  let G (s : ℝ) (z : X) := L/2 * ((y z*f z)*e s z)
  let B (z : X) := ‖L/2‖ * ‖y z*f z‖
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s => hf.aestronglyMeasurable.mul (he s)
  have hi : Integrable (F t) μ := hf.norm.mono'
    (hf.aestronglyMeasurable.mul (he t)) (hp.mono fun z hz => by
      change ‖f z * e t z‖ ≤ ‖f z‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb t ht z hz))
  have hi' : AEStronglyMeasurable (G t) μ :=
    aestronglyMeasurable_const.mul (hg.aestronglyMeasurable.mul (he t))
  have hB : Integrable B μ := hg.norm.const_mul _
  have hle : ∀ᵐ z ∂μ, ∀ s ∈ I, ‖G s z‖ ≤ B z := by
    filter_upwards [hp] with z hz
    intro s hs
    dsimp only [G,B]
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hb s hs z hz))
      (norm_nonneg _)
  have hd : ∀ᵐ z ∂μ, ∀ s ∈ I, HasDerivAt (fun r => F r z) (G s z) s :=
    ae_of_all _ fun z s _ => tilt_derivative R L (y z) (f z) s
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hn hm hi hi' hle hB hd).2
  rw [← integral_const_mul]
  exact h

end DufetelleMath.Analysis
