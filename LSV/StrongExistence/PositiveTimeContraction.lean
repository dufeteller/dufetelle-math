/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage from positive-time contraction to equality from the initial time. -/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

/-- Contraction of the expected distance on every positive-time interval
implies indistinguishability for the bounded stopped paths. The bound is an
integrable random variable, so the estimate can also be used on an initial
localizing event. -/
theorem continuous_paths_ae_eq_of_positive_time_contraction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T : ℝ} (hT : 0 ≤ T)
    (X Y : Ω → C(Icc (0 : ℝ) T, ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (h0 : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT⟩ = Y ω ⟨0, le_rfl, hT⟩)
    (M : Ω → ℝ) (hM : Integrable M μ)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |X ω t - Y ω t| ≤ M ω)
    (hc : ∀ s t : Icc (0 : ℝ) T, 0 < s.val → s ≤ t →
      (∫ ω, |X ω t - Y ω t| ∂μ) ≤ ∫ ω, |X ω s - Y ω s| ∂μ) :
    X =ᵐ[μ] Y := by
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let D : Icc (0 : ℝ) T → Ω → ℝ := fun t ω => |X ω t - Y ω t|
  have hm (t) : AEStronglyMeasurable (D t) μ :=
    (continuous_abs.measurable.comp (((ContinuousMap.measurable_eval t).comp hX).sub
      ((ContinuousMap.measurable_eval t).comp hY))).aestronglyMeasurable
  have hDi (t) : Integrable (D t) μ := hM.mono' (hm t)
    (hb.mono (fun ω h => by simpa only [Real.norm_eq_abs, D, abs_abs] using h t))
  have hEq (t : Icc (0 : ℝ) T) : ∀ᵐ ω ∂μ, X ω t = Y ω t := by
    by_cases ht : 0 < t.val
    · let δ (n : ℕ) : Icc (0 : ℝ) T := ⟨t.val / ((n : ℝ) + 1), by
          refine ⟨by positivity, ?_⟩
          exact (div_le_self ht.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans t.property.2⟩
      have hd : Tendsto δ atTop (𝓝 z) := by
        apply tendsto_subtype_rng.2
        simpa [δ, z, Function.comp_def] using
          (tendsto_const_div_atTop_nhds_zero_nat t.val).comp (tendsto_add_atTop_nat 1)
      have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => D (δ n) ω) atTop (𝓝 (0 : ℝ)) := by
        filter_upwards [h0] with ω hw
        have hcont : Continuous (fun t => D t ω) := ((X ω).continuous.sub (Y ω).continuous).abs
        simpa [D, z, hw, Function.comp_def] using (hcont.tendsto z).comp hd
      have hlim := tendsto_integral_of_dominated_convergence M (fun n => hm (δ n)) hM
        (fun n => hb.mono (fun ω h => by simpa only [Real.norm_eq_abs, D, abs_abs] using h (δ n))) hconv
      have hle : (∫ ω, D t ω ∂μ) ≤ 0 := by
        apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim)
        intro n
        apply hc (δ n) t (by change 0 < t.val / ((n : ℝ) + 1); positivity)
        change t.val / ((n : ℝ) + 1) ≤ t.val
        exact div_le_self ht.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω => abs_nonneg _))
        (hDi t)).1 (le_antisymm hle (integral_nonneg (fun _ => abs_nonneg _)))
      exact hzero.mono (fun _ h => sub_eq_zero.mp (abs_eq_zero.mp h))
    · have he : t = z := Subtype.ext (le_antisymm (le_of_not_gt ht) t.property.1)
      simpa only [he] using h0
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let : Countable S := hSc.to_subtype
  have he : ∀ᵐ ω ∂μ, ∀ t : S, X ω t.val = Y ω t.val := ae_all_iff.2 (fun t => hEq t.val)
  filter_upwards [he] with ω hω
  apply ContinuousMap.ext
  have hS : EqOn (X ω) (Y ω) S := fun t ht => hω ⟨t, ht⟩
  intro t
  exact hS.closure (X ω).continuous (Y ω).continuous (hSd t)

end LSV
