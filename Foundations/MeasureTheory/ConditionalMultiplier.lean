/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditioned multipliers and normalized ratios

The integrability of the scaled variable suffices for scaling an
identified conditional moment. Positivity of the multiplier and moment
then gives a positive denominator and cancellation almost everywhere.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace LSV

/-- Pull out an almost everywhere measurable conditioned multiplier,
with integrability of the product supplied directly. -/
theorem conditional_moment_mul_of_integrable {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (V M H : Ω → ℝ) (hi : Integrable V μ)
    (hM : M =ᵐ[μ] μ[V | m]) (hH : AEStronglyMeasurable[m] H μ)
    (hprod : Integrable (fun ω => H ω * V ω) μ) :
    Integrable (fun ω => H ω * M ω) μ ∧
      (fun ω => H ω * M ω) =ᵐ[μ] μ[fun ω => H ω * V ω | m] := by
  have hp := condExp_mul_of_aestronglyMeasurable_left hH hprod hi
  have he : (fun ω => H ω * M ω) =ᵐ[μ] μ[fun ω => H ω * V ω | m] := by
    filter_upwards [hM, hp] with ω hω hpω
    exact (congrArg (H ω * ·) hω).trans hpω.symm
  exact ⟨integrable_condExp.congr he.symm, he⟩

/-- Positive conditioned multipliers leave the normalized quotient
unchanged almost everywhere, even when the multiplier is unbounded. -/
theorem conditional_variance_multiplier_of_integrable {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (V M H : Ω → ℝ) (hi : Integrable V μ)
    (hM : M =ᵐ[μ] μ[V | m]) (hH : AEStronglyMeasurable[m] H μ)
    (hprod : Integrable (fun ω => H ω * V ω) μ)
    (hHp : ∀ᵐ ω ∂μ, 0 < H ω) (hMp : ∀ᵐ ω ∂μ, 0 < M ω) :
    Integrable (fun ω => H ω * M ω) μ ∧
      (fun ω => H ω * M ω) =ᵐ[μ] μ[fun ω => H ω * V ω | m] ∧
      ∀ᵐ ω ∂μ, 0 < H ω * M ω ∧ H ω * V ω / (H ω * M ω) = V ω / M ω := by
  obtain ⟨hI, he⟩ := conditional_moment_mul_of_integrable m μ V M H hi hM hH hprod
  refine ⟨hI, he, ?_⟩
  filter_upwards [hHp, hMp] with ω hp hq
  exact ⟨mul_pos hp hq, mul_div_mul_left (V ω) (M ω) hp.ne'⟩

/-- A strictly positive integrable variable and its conditional mean
give a normalized quotient with conditional mean one. Integrability of
the quotient follows from calibration by truncating the reciprocal. -/
theorem conditional_ratio_of_positive {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V M : Ω → ℝ) (hi : Integrable V μ) (hV : ∀ᵐ w ∂μ, 0 < V w)
    (hMm : Measurable[m] M) (hM : M =ᵐ[μ] μ[V | m]) :
    (∀ᵐ w ∂μ, 0 < M w) ∧ Integrable (fun w => V w / M w) μ ∧
      μ[fun w => V w / M w | m] =ᵐ[μ] fun _ => 1 := by
  let A := {w | M w ≤ 0}
  have hA : MeasurableSet[m] A := measurableSet_le hMm measurable_const
  have hA' := hm A hA
  have hM₀ : ∀ᵐ w ∂μ, 0 ≤ M w :=
    (condExp_nonneg (m := m) (hV.mono (fun _ hw => hw.le))).trans_eq hM.symm
  have hpos : ∀ᵐ w ∂μ, 0 < M w := by
    have hz : (∫ w in A, V w ∂μ) = 0 := by
      rw [← setIntegral_condExp (μ := μ) (m₀ := mΩ) (m := m) hm hi hA,
        integral_congr_ae (ae_restrict_of_ae hM.symm)]
      exact integral_eq_zero_of_ae (by
        filter_upwards [ae_restrict_of_ae hM₀,ae_restrict_mem hA'] with w hw hw'
        exact le_antisymm hw' hw)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hV.mono (fun _ h => h.le))) hi.integrableOn).mp hz
    have hh : ∀ᵐ w ∂μ.restrict A, False := by
      filter_upwards [hzero,ae_restrict_of_ae hV] with w hw hv
      exact hv.ne' hw
    have hnull := (ae_restrict_iff' hA').mp hh
    exact hnull.mono (fun _ hw => lt_of_not_ge hw)
  let H := fun w => (M w)⁻¹
  let Hn := fun (n : ℕ) w => min (H w) (n : ℝ)
  have hH : Measurable[m] H := hMm.inv
  have hH₀ : ∀ᵐ w ∂μ, 0 ≤ H w := hpos.mono (fun _ hw => (inv_pos.mpr hw).le)
  have hHn (n : ℕ) : Measurable[m] (Hn n) := hH.min measurable_const
  have hHI (n : ℕ) : Integrable (fun w => Hn n w * V w) μ := by
    refine hi.bdd_mul (c := (n : ℝ)) ((hHn n).mono hm le_rfl).aestronglyMeasurable ?_
    filter_upwards [hH₀] with w hw
    rw [Real.norm_of_nonneg (le_min hw (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hprod n := conditional_moment_mul_of_integrable m μ V M (Hn n) hi hM
    (hHn n).stronglyMeasurable.aestronglyMeasurable (hHI n)
  have hbudget (n : ℕ) : (∫⁻ w, ENNReal.ofReal (Hn n w * V w) ∂μ) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hHI n) (by
      filter_upwards [hV,hH₀] with w hv hh
      exact mul_nonneg (le_min hh (Nat.cast_nonneg n)) hv.le)]
    rw [← integral_condExp (μ := μ) (m₀ := mΩ) (m := m) hm,integral_congr_ae (hprod n).2.symm]
    have hle : (∫ w, Hn n w * M w ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
      apply integral_mono_ae (hprod n).1 (integrable_const 1)
      filter_upwards [hpos] with w hw
      exact (mul_le_mul_of_nonneg_right (min_le_left (H w) (n : ℝ)) hw.le).trans_eq
        (inv_mul_cancel₀ hw.ne')
    exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)
  have hfinal : (∫⁻ w, ENNReal.ofReal (H w * V w) ∂μ) ≤ 1 := by
    have ht (w : Ω) : Tendsto (fun n => ENNReal.ofReal (Hn n w * V w)) atTop
        (𝓝 (ENNReal.ofReal (H w * V w))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈H w⌉₊] with n hn
      have hh : H w ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      rw [show Hn n w = H w from min_eq_left hh]
    calc
      _ = ∫⁻ w, liminf (fun n => ENNReal.ofReal (Hn n w * V w)) atTop ∂μ :=
        lintegral_congr (fun w => (ht w).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ w, ENNReal.ofReal (Hn n w * V w) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (((hHn n).mono hm le_rfl).aemeasurable.mul hi.aemeasurable).ennreal_ofReal)
      _ ≤ 1 := liminf_le_of_frequently_le' (.of_forall hbudget)
  have hI : Integrable (fun w => H w * V w) μ :=
    ⟨((hH.mono hm le_rfl).aestronglyMeasurable.mul hi.aestronglyMeasurable),
      (hasFiniteIntegral_iff_ofReal (hH₀.and hV |>.mono (fun _ hw => mul_nonneg hw.1 hw.2.le))).2
        (hfinal.trans_lt ENNReal.one_lt_top)⟩
  have hEq := (conditional_moment_mul_of_integrable m μ V M H hi hM
    hH.stronglyMeasurable.aestronglyMeasurable hI).2
  have hOne : (fun w => H w * M w) =ᵐ[μ] fun _ => (1 : ℝ) :=
    hpos.mono (fun _ hw => inv_mul_cancel₀ hw.ne')
  simpa only [H,← div_eq_mul_inv, mul_comm ((M _)⁻¹)] using
    (show (∀ᵐ w ∂μ, 0 < M w) ∧ Integrable (fun w => H w * V w) μ ∧
      μ[fun w => H w * V w | m] =ᵐ[μ] fun _ => 1 from ⟨hpos,hI,hEq.symm.trans hOne⟩)

end LSV
