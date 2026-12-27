/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mean-square convergence

The squared norm in `Lp E 2 μ` is the integrated squared norm of a
representative. Consequently, convergence in `Lp E 2 μ` is equivalent
to vanishing mean-square error along any filter.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

set_option autoImplicit false

namespace LSV

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω}

/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
theorem toLp_two_norm_sq {f : Ω → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo, inv_eq_one_div, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

/-- Convergence in `L²` along a filter is equivalent to vanishing mean-square error. -/
theorem _root_.DufetelleMath.MeasureTheory.tendsto_toLp_two_iff_integral_norm_sub_sq {ι : Type*} {l : Filter ι}
    {X : ι → Ω → E} {Y : Ω → E} (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    Tendsto (fun i => (hX i).toLp (X i)) l (𝓝 (hY.toLp Y)) ↔
      Tendsto (fun i => ∫ ω, ‖X i ω - Y ω‖ ^ 2 ∂μ) l (𝓝 0) := by
  have he (i : ι) :
      dist ((hX i).toLp (X i)) (hY.toLp Y) ^ 2 = ∫ ω, ‖X i ω - Y ω‖ ^ 2 ∂μ := by
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    exact toLp_two_norm_sq ((hX i).sub hY)
  simp_rw [← he]
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    simpa only [zero_pow two_ne_zero] using h.pow 2
  · intro h
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h.sqrt

/-- Mean-square convergence implies convergence of the integrated squared norms. -/
theorem tendsto_integral_norm_sq_of_integral_norm_sub_sq {ι : Type*} {l : Filter ι}
    {X : ι → Ω → E} {Y : Ω → E} (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ)
    (h : Tendsto (fun i => ∫ ω, ‖X i ω - Y ω‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ‖X i ω‖ ^ 2 ∂μ) l (𝓝 (∫ ω, ‖Y ω‖ ^ 2 ∂μ)) := by
  have hLp := (DufetelleMath.MeasureTheory.tendsto_toLp_two_iff_integral_norm_sub_sq hX hY).2 h
  simpa only [toLp_two_norm_sq] using hLp.norm.pow 2

end LSV
