/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Conditional Jensen at strictly positive variables for negative powers. -/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

private theorem convexOn_rpow_negative {a p : ℝ} (ha : 0 < a) (hp : p < 0) :
    ConvexOn ℝ (Ici a) (fun x : ℝ => x ^ p) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ p) (Ici a) :=
    fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (ha.trans_le hx).ne')).continuousWithinAt
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => p * x ^ (p - 1))
    (f'' := fun x => p * ((p - 1) * x ^ (p - 1 - 1))) (convex_Ici a) hc
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le (interior_subset hx)).ne')).hasDerivWithinAt
  · intro x hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le (interior_subset hx)).ne')).const_mul p).hasDerivWithinAt
  · intro x hx
    exact mul_nonneg_of_nonpos_of_nonpos hp.le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (ha.trans_le (interior_subset hx)).le _))

/-- The conditional expectation of an integrable positive variable
preserves the bound on negative powers. The strictly positive version is
specified only almost everywhere. -/
theorem conditional_negative_power_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ] (Y M : Ω → ℝ)
    (hY : Integrable Y μ) (hY₀ : ∀ᵐ w ∂μ, 0 < Y w)
    (hM : M =ᵐ[μ] μ[Y | m]) (hM₀ : ∀ᵐ w ∂μ, 0 < M w)
    {p : ℝ} (hp : p < 0) (hI : Integrable (fun w => Y w ^ p) μ) :
    (fun w => M w ^ p) ≤ᵐ[μ] μ[fun w => Y w ^ p | m] := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hstep (n : ℕ) : ∀ᵐ w ∂μ, (M w + e n) ^ p ≤ (μ[fun w => Y w ^ p | m]) w := by
    let V := fun w => Y w + e n
    let g := fun x : ℝ => x ^ p
    have hV : Integrable V μ := hY.add (integrable_const _)
    have hdom : ∀ᵐ w ∂μ, g (V w) ≤ Y w ^ p := by
      filter_upwards [hY₀] with w hw
      exact (Real.rpow_le_rpow_iff_of_neg (by dsimp [V]; positivity) hw hp).2
        (le_add_of_nonneg_right (he n).le)
    have hi : Integrable (g ∘ V) μ := hI.mono'
      (hV.aemeasurable.pow_const p).aestronglyMeasurable (by
        filter_upwards [hdom,hY₀] with w hd hw
        change ‖V w ^ p‖ ≤ _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by dsimp [V]; positivity) _)]
        exact hd)
    have hj := (convexOn_rpow_negative (he n) hp).map_condExp_le (μ := μ) (mα := mΩ) hm
      (show LowerSemicontinuousOn g (Ici (e n)) from
        (show ContinuousOn g (Ici (e n)) from fun x hx =>
          (Real.continuousAt_rpow_const x p (Or.inl ((he n).trans_le hx).ne')).continuousWithinAt).lowerSemicontinuousOn)
      (hY₀.mono (fun w hw => show e n ≤ Y w + e n from le_add_of_nonneg_left hw.le))
      isClosed_Ici hV hi
    have hce : μ[V | m] =ᵐ[μ] fun w => (μ[Y | m]) w + e n := by
      have hh := condExp_add hY (integrable_const (e n)) m
      filter_upwards [hh] with w hw
      change (μ[V | m]) w = (μ[Y | m]) w + (μ[fun _ => e n | m]) w at hw
      rwa [condExp_const hm] at hw
    have hmono := condExp_mono (m := m) hi hI hdom
    filter_upwards [hM,hj,hce,hmono] with w hMw hJ hCe hMo
    change g ((μ[V | m]) w) ≤ _ at hJ
    rw [hCe, ← hMw] at hJ
    exact hJ.trans hMo
  filter_upwards [ae_all_iff.2 hstep,hM₀] with w hw hpos
  have ht : Tendsto (fun n => (M w + e n) ^ p) atTop (𝓝 (M w ^ p)) := by
    have h : Tendsto (fun n => M w + e n) atTop (𝓝 (M w)) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto.comp h
  exact le_of_tendsto' ht hw

end LSV
