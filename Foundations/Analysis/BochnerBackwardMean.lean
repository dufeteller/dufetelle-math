/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyDifferenceQuotients
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Backward means in Bochner L2. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Translation to earlier times as a continuous family acting on
the square-integrable field on the whole real line. -/
noncomputable def backwardShiftLp (u : Lp E 2 (volume : Measure ℝ)) (r : ℝ) :
    Lp E 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun t => t-r) (measurePreserving_sub_right volume r) u

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_backwardShiftLp (u : Lp E 2 (volume : Measure ℝ)) :
    Continuous (backwardShiftLp u) := by
  let f (r : ℝ) : C(ℝ,ℝ) := ⟨fun t => t-r, by fun_prop⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2-p.1)
    fun_prop
  exact continuous_const.compMeasurePreservingLp hf
    (fun r => measurePreserving_sub_right volume r) (by norm_num)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem backwardShiftLp_zero (u : Lp E 2 (volume : Measure ℝ)) : backwardShiftLp u 0 = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume (0 : ℝ))]
    with t ht
  change backwardShiftLp u 0 t = u (t-0) at ht
  rwa [sub_zero] at ht

/-- The Bochner integral of backward translates over a time interval,
divided by the interval length. -/
noncomputable def backwardMeanLp (u : Lp E 2 (volume : Measure ℝ)) (h : ℝ) :
    Lp E 2 (volume : Measure ℝ) :=
  h⁻¹ • (∫ r in 0..h, backwardShiftLp u r)

/-- Backward averaging converges strongly in the Bochner norm. -/
theorem tendsto_backwardMeanLp (u : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (backwardMeanLp u) (𝓝[>] 0) (𝓝 u) := by
  let f (z : ℝ × ℝ) := backwardShiftLp u z.2
  have hc : Continuous f := (continuous_backwardShiftLp u).comp continuous_snd
  have hi (h : ℝ) (_ : 0 < h) : IntervalIntegrable (fun r => f (h,r)) volume 0 h :=
    (continuous_backwardShiftLp u).intervalIntegrable _ _
  have h := tendsto_rightAverage_of_continuousAt f hc.continuousAt hi
  change Tendsto (backwardMeanLp u) (𝓝[>] 0) (𝓝 (backwardShiftLp u 0)) at h
  rwa [backwardShiftLp_zero] at h

/-- Integration of a square-integrable field over a bounded interval,
viewed as a bounded linear map. -/
noncomputable def integralIocLp (a b : ℝ) : Lp E 2 (volume : Measure ℝ) →L[ℝ] E :=
  let scalar : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let χ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp (μ := (volume : Measure ℝ)) (s := Ioc a b) 2 measurableSet_Ioc
      ((measure_Ioc_lt_top (μ := volume) (a := a) (b := b)).ne) 1
  scalar.lpPairing volume 2 2 χ

theorem integralIocLp_apply (a b : ℝ) (u : Lp E 2 (volume : Measure ℝ)) :
    integralIocLp (E := E) a b u = ∫ t in Ioc a b, u t := by
  let χ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp (μ := (volume : Measure ℝ)) (s := Ioc a b) 2 measurableSet_Ioc
      ((measure_Ioc_lt_top (μ := volume) (a := a) (b := b)).ne) 1
  change (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing volume 2 2 χ u = _
  rw [ContinuousLinearMap.lpPairing_eq_integral,
    ← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc a b))]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume)
      (s := Ioc a b) (c := (1 : ℝ)) (hs := measurableSet_Ioc) (hμs := measure_Ioc_lt_top.ne)]
    with t ht
  change χ t = _ at ht
  change χ t • u t = _
  rw [ht]
  by_cases h : t ∈ Ioc a b <;> simp [indicator, h]

end DufetelleMath.Analysis
