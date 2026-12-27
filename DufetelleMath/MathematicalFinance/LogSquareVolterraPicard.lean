/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraBand
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Factorial Picard convergence and uniqueness for the log-square Volterra equation. -/

open MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
namespace LogSquareVolterraData

variable (d : LogSquareVolterraData)

/-- The factor outside the time integral in the comparison estimate. -/
noncomputable def updateLipschitz : ℝ := d.gUpper * d.kernelLipschitz / d.mLower^2

theorem updateLipschitz_nonneg : 0 ≤ d.updateLipschitz := by
  have hg := d.g_mem 0 ⟨le_rfl, d.T_nonneg⟩
  exact div_nonneg (mul_nonneg (d.gLower_pos.le.trans (hg.1.trans hg.2)) d.kernelLipschitz_nonneg)
    (sq_nonneg _)

private theorem integrate_factorial_budget (r M t : ℝ) (n : ℕ) :
    r * (∫ s in 0..t, M * ((r*s)^n / (Nat.factorial n : ℝ))) =
      M * ((r*t)^(n+1) / (Nat.factorial (n+1) : ℝ)) := by
  have h (s : ℝ) : M * ((r*s)^n / (Nat.factorial n : ℝ)) = (M * r^n / (Nat.factorial n : ℝ)) * s^n := by
    rw [mul_pow]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ r]
  field_simp [show (Nat.factorial n : ℝ) ≠ 0 by positivity,
    show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem iterate_measurable_and_mem {b : ℝ → ℝ} (hb : Measurable b)
    (hBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper) (n : ℕ) :
    Measurable ((d.bandUpdate^[n]) b) ∧
      (∀ t ∈ Icc 0 d.T, ((d.bandUpdate^[n]) b) t ∈ Icc d.bLower d.bUpper) := by
  induction n with
  | zero => exact ⟨hb, hBand⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨d.measurable_bandUpdate ih.1, fun _ ht => d.bandUpdate_mem ih.1 ih.2 ht⟩

/-- At every time the (n)-fold Picard iteration gains the factorial
from chronological iteration. The estimate retains its time-dependent
power before the supremum over maturities. -/
theorem abs_iterate_bandUpdate_sub_le {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 d.T, |b t-c t| ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    |((d.bandUpdate^[n]) b) t - ((d.bandUpdate^[n]) c) t| ≤
      M * ((d.updateLipschitz*t)^n / (Nat.factorial n : ℝ)) := by
  induction n generalizing t with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one] using hM t ht
  | succ n ih =>
    obtain ⟨hbₙ, hBₙ⟩ := d.iterate_measurable_and_mem hb hbBand n
    obtain ⟨hcₙ, hCₙ⟩ := d.iterate_measurable_and_mem hc hcBand n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bandUpdate, bandUpdate,
      piecewise_eq_of_mem _ _ _ ht, piecewise_eq_of_mem _ _ _ ht]
    refine (d.abs_update_sub_le hbₙ hcₙ hBₙ hCₙ ht).trans ?_
    have hI : IntervalIntegrable (fun s => M * ((d.updateLipschitz*s)^n / (Nat.factorial n : ℝ))) volume 0 t :=
      (show Continuous (fun s : ℝ => M * ((d.updateLipschitz*s)^n / (Nat.factorial n : ℝ))) from by
        fun_prop).intervalIntegrable _ _
    have hInt := intervalIntegral.integral_mono_on ht.1
      (d.abs_sub_intervalIntegrable hbₙ hcₙ hBₙ hCₙ ht) hI
      (fun s hs => ih ⟨hs.1, hs.2.trans ht.2⟩)
    calc
      _ ≤ d.updateLipschitz * (∫ s in 0..t, M * ((d.updateLipschitz*s)^n / (Nat.factorial n : ℝ))) :=
        mul_le_mul_of_nonneg_left hInt d.updateLipschitz_nonneg
      _ = _ := integrate_factorial_budget _ _ _ _

private theorem tendsto_update_of_pointwise {b : ℕ → ℝ → ℝ} {c : ℝ → ℝ}
    (hb : ∀ n, Measurable (b n))
    (hBand : ∀ n t, t ∈ Icc 0 d.T → b n t ∈ Icc d.bLower d.bUpper)
    (hc : Measurable c) (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    (hLim : ∀ t, t ∈ Icc 0 d.T → Tendsto (fun n => b n t) atTop (𝓝 (c t)))
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    Tendsto (fun n => d.update (b n) t) atTop (𝓝 (d.update c t)) := by
  let K := fun (f : ℝ → ℝ) s => d.drift (s,t) * f s + d.leverage (s,t) * Real.sqrt (f s)
  let M := d.driftUpper * d.bUpper + d.leverageUpper * Real.sqrt d.bUpper
  have hInt : Tendsto (fun n => ∫ s in 0..t, K (b n) s) atTop (𝓝 (∫ s in 0..t, K c s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      have hn := d.intervalIntegrable_kernel (hb n) (fun s hs =>
        ⟨d.bLower_pos.le.trans (hBand n s hs).1,(hBand n s hs).2⟩) ht
      exact (intervalIntegrable_iff.mp hn).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      have hB := d.drift_mem s t hs.1.le hs.2 ht.2
      have hC := d.leverage_mem s t hs.1.le hs.2 ht.2
      have hbn := hBand n s ⟨hs.1.le, hs.2.trans ht.2⟩
      change ‖d.drift (s,t) * b n s + d.leverage (s,t) * Real.sqrt (b n s)‖ ≤ M
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
        (mul_nonneg hB.1 (d.bLower_pos.le.trans hbn.1)) (mul_nonneg hC.1 (Real.sqrt_nonneg _)))]
      exact add_le_add (mul_le_mul hB.2 hbn.2 (d.bLower_pos.le.trans hbn.1) d.driftUpper_nonneg)
        (mul_le_mul hC.2 (Real.sqrt_le_sqrt hbn.2) (Real.sqrt_nonneg _) d.leverageUpper_nonneg)
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      have hl := hLim s ⟨hs.1.le, hs.2.trans ht.2⟩
      exact (hl.const_mul _).add ((Real.continuous_sqrt.continuousAt.tendsto.comp hl).const_mul _)
  have hcFactor := (d.rateFactor_mem hc (fun s hs =>
    ⟨d.bLower_pos.le.trans (hcBand s hs).1,(hcBand s hs).2⟩) ht).1
  exact tendsto_const_nhds.div (tendsto_const_nhds.add hInt) (d.mLower_pos.trans_le hcFactor).ne'

private theorem abs_sub_le_bUpper {x y : ℝ} (hx : x ∈ Icc d.bLower d.bUpper)
    (hy : y ∈ Icc d.bLower d.bUpper) : |x-y| ≤ d.bUpper := by
  rw [abs_le]
  exact ⟨by linarith only [hx.1, hy.2, d.bLower_pos], by linarith only [hx.2, hy.1, d.bLower_pos]⟩

/-- Picard iteration of the Volterra quotient constructs a measurable
positive leverage on the manuscript's invariant band. -/
theorem exists_measurable_market_rate :
    ∃ b : ℝ → ℝ, Measurable b ∧ (∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper) ∧
      (∀ t ∈ Icc 0 d.T, b t * d.rateFactor b t = d.g t) := by
  let start := fun _ : ℝ => d.bLower
  let step := d.bandUpdate
  let iter := fun n => (step^[n]) start
  have hStart : ∀ t ∈ Icc 0 d.T, start t ∈ Icc d.bLower d.bUpper :=
    fun _ _ => ⟨le_rfl, d.bLower_le_bUpper⟩
  have hIter (n : ℕ) := d.iterate_measurable_and_mem measurable_const hStart n
  have hInit : ∀ t ∈ Icc 0 d.T, |start t - step start t| ≤ d.bUpper :=
    fun t ht => d.abs_sub_le_bUpper (hStart t ht) (d.bandUpdate_mem measurable_const hStart ht)
  have hEx (t : ℝ) : ∃ x : ℝ, Tendsto (fun n => iter n t) atTop (𝓝 x) := by
    by_cases ht : t ∈ Icc 0 d.T
    · apply cauchySeq_tendsto_of_complete
      refine cauchySeq_of_dist_le_of_summable
        (fun n => d.bUpper * ((d.updateLipschitz*t)^n / (Nat.factorial n : ℝ))) ?_
        ((Real.summable_pow_div_factorial (d.updateLipschitz*t)).mul_left d.bUpper)
      intro n
      change dist (((step^[n]) start) t) (((step^[n.succ]) start) t) ≤ _
      rw [Real.dist_eq, Function.iterate_succ_apply]
      exact d.abs_iterate_bandUpdate_sub_le measurable_const (d.measurable_bandUpdate measurable_const)
        hStart (fun _ hs => d.bandUpdate_mem measurable_const hStart hs) hInit n ht
    · refine ⟨d.bLower, ?_⟩
      have hOut (n : ℕ) : iter n t = d.bLower := by
        cases n with
        | zero => rfl
        | succ n =>
          simp only [iter, Function.iterate_succ_apply', step, bandUpdate, piecewise_eq_of_notMem _ _ _ ht]
      simp_rw [hOut]
      exact tendsto_const_nhds
  choose b hLim using hEx
  have hb : Measurable b :=
    measurable_of_tendsto_metrizable' atTop (fun n => (hIter n).1) (tendsto_pi_nhds.mpr hLim)
  have hBand (t : ℝ) (ht : t ∈ Icc 0 d.T) : b t ∈ Icc d.bLower d.bUpper :=
    isClosed_Icc.mem_of_tendsto (hLim t) (Eventually.of_forall fun n => (hIter n).2 t ht)
  refine ⟨b, hb, hBand, ?_⟩
  intro t ht
  have hu := d.tendsto_update_of_pointwise (fun n => (hIter n).1) (fun n => (hIter n).2)
    hb hBand (fun s _ => hLim s) ht
  have hs : Tendsto (fun n => d.update (iter n) t) atTop (𝓝 (b t)) := by
    have hh := (hLim t).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, iter, ← Nat.succ_eq_add_one,
      Function.iterate_succ_apply', step, bandUpdate, piecewise_eq_of_mem _ _ _ ht] using hh
  have hf := d.rateFactor_mem hb (fun s hs => ⟨d.bLower_pos.le.trans (hBand s hs).1,
    (hBand s hs).2⟩) ht
  exact (eq_div_iff (d.mLower_pos.trans_le hf.1).ne').mp (tendsto_nhds_unique hs hu)

private theorem rateFactor_congr {b c : ℝ → ℝ} (h : EqOn b c (Icc 0 d.T))
    {t : ℝ} (ht : t ∈ Icc 0 d.T) : d.rateFactor b t = d.rateFactor c t := by
  unfold rateFactor
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  dsimp only
  rw [h (show s ∈ Icc 0 d.T from ⟨hs.1, hs.2.trans ht.2⟩)]

private theorem fixed_extension_of_market_rate {b : ℝ → ℝ} (hb : Measurable b)
    (hPos : ∀ t ∈ Icc 0 d.T, 0 ≤ b t)
    (hEq : ∀ t ∈ Icc 0 d.T, b t * d.rateFactor b t = d.g t) :
    let b' := (Icc 0 d.T).piecewise b (fun _ => d.bLower)
    Measurable b' ∧ (∀ t ∈ Icc 0 d.T, b' t ∈ Icc d.bLower d.bUpper) ∧
      d.bandUpdate b' = b' := by
  let b' := (Icc 0 d.T).piecewise b (fun _ => d.bLower)
  have he : EqOn b' b (Icc 0 d.T) := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have hB (t : ℝ) (ht : t ∈ Icc 0 d.T) : b' t ∈ Icc d.bLower d.bUpper :=
    he ht ▸ d.mem_band_of_market_rate hb hPos hEq ht
  have hM : Measurable b' := hb.piecewise measurableSet_Icc measurable_const
  refine ⟨hM,hB,?_⟩
  funext t
  change d.bandUpdate b' t = b' t
  by_cases ht : t ∈ Icc 0 d.T
  · have hf := (d.rateFactor_mem hM (fun s hs =>
      ⟨d.bLower_pos.le.trans (hB s hs).1,(hB s hs).2⟩) ht).1
    rw [bandUpdate, piecewise_eq_of_mem _ _ _ ht, update, div_eq_iff (d.mLower_pos.trans_le hf).ne',
      d.rateFactor_congr he ht, he ht, hEq t ht]
  · simp only [bandUpdate, b', piecewise_eq_of_notMem _ _ _ ht]

/-- Every measurable nonnegative solution of the Volterra market equation
agrees with the positive bounded solution on the whole horizon. -/
theorem eqOn_of_market_rate_eq {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbPos : ∀ t ∈ Icc 0 d.T, 0 ≤ b t) (hcPos : ∀ t ∈ Icc 0 d.T, 0 ≤ c t)
    (hbEq : ∀ t ∈ Icc 0 d.T, b t * d.rateFactor b t = d.g t)
    (hcEq : ∀ t ∈ Icc 0 d.T, c t * d.rateFactor c t = d.g t) :
    EqOn b c (Icc 0 d.T) := by
  let b' := (Icc 0 d.T).piecewise b (fun _ => d.bLower)
  let c' := (Icc 0 d.T).piecewise c (fun _ => d.bLower)
  obtain ⟨hbM, hbB, hbFixed⟩ : Measurable b' ∧
      (∀ t ∈ Icc 0 d.T, b' t ∈ Icc d.bLower d.bUpper) ∧ d.bandUpdate b' = b' :=
    d.fixed_extension_of_market_rate hb hbPos hbEq
  obtain ⟨hcM, hcB, hcFixed⟩ : Measurable c' ∧
      (∀ t ∈ Icc 0 d.T, c' t ∈ Icc d.bLower d.bUpper) ∧ d.bandUpdate c' = c' :=
    d.fixed_extension_of_market_rate hc hcPos hcEq
  have hI {e : ℝ → ℝ} (hFixed : d.bandUpdate e = e) (n : ℕ) :
      (d.bandUpdate^[n]) e = e := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hFixed]
  intro t ht
  have hEstimate (n : ℕ) : |b' t-c' t| ≤ d.bUpper * ((d.updateLipschitz*t)^n / (Nat.factorial n : ℝ)) := by
    have h := d.abs_iterate_bandUpdate_sub_le hbM hcM hbB hcB
      (fun s hs => d.abs_sub_le_bUpper (hbB s hs) (hcB s hs)) n ht
    simpa only [hI hbFixed n, hI hcFixed n] using h
  have hLim : Tendsto (fun n => d.bUpper * ((d.updateLipschitz*t)^n / (Nat.factorial n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (d.updateLipschitz*t)).tendsto_atTop_zero.const_mul d.bUpper
  have hZero := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hLim hEstimate)
  simpa only [b', c', piecewise_eq_of_mem _ _ _ ht] using sub_eq_zero.mp hZero

/-- The factor on a deterministic prefix depends only on the almost
everywhere leverage class on the full horizon. -/
theorem rateFactor_congr_ae {b c : ℝ → ℝ} (h : b =ᵐ[volume.restrict (Ioc 0 d.T)] c)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) : d.rateFactor b t = d.rateFactor c t := by
  unfold rateFactor
  congr 1
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  have he := h.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
  filter_upwards [he] with s hs
  rw [hs]

/-- Every measurable almost-everywhere nonnegative solution of the market
equation has a representative in the pointwise positive band. -/
theorem exists_representative_market_rate_of_ae {b : ℝ → ℝ} (hb : Measurable b)
    (hPos : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), 0 ≤ b t)
    (hEq : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), b t * d.rateFactor b t = d.g t) :
    ∃ c : ℝ → ℝ, Measurable c ∧ b =ᵐ[volume.restrict (Ioc 0 d.T)] c ∧
      (∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper) ∧
      (∀ t ∈ Icc 0 d.T, c t * d.rateFactor c t = d.g t) := by
  let b₀ := fun t => max (b t) 0
  let c := d.bandUpdate b₀
  have hb₀ : Measurable b₀ := hb.max measurable_const
  have e₀ : b =ᵐ[volume.restrict (Ioc 0 d.T)] b₀ :=
    hPos.mono fun t ht => (max_eq_left ht).symm
  have hF (t : ℝ) (ht : t ∈ Icc 0 d.T) : 0 < d.rateFactor b₀ t :=
    d.mLower_pos.trans_le (d.mLower_le_rateFactor_of_nonneg (fun _ _ => le_max_right _ _) ht)
  have he : b =ᵐ[volume.restrict (Ioc 0 d.T)] c := by
    filter_upwards [hEq, ae_restrict_mem measurableSet_Ioc] with t he ht
    have ht' : t ∈ Icc 0 d.T := ⟨ht.1.le, ht.2⟩
    change b t = d.bandUpdate b₀ t
    rw [bandUpdate, piecewise_eq_of_mem _ _ _ ht', update, eq_div_iff (hF t ht').ne',
      ← d.rateFactor_congr_ae e₀ ht']
    exact he
  have hc : Measurable c := d.measurable_bandUpdate hb₀
  have hcPos (t : ℝ) (ht : t ∈ Icc 0 d.T) : 0 ≤ c t := by
    change 0 ≤ d.bandUpdate b₀ t
    rw [bandUpdate, piecewise_eq_of_mem _ _ _ ht, update]
    exact div_nonneg (d.gLower_pos.le.trans (d.g_mem t ht).1) (hF t ht).le
  have hcEq (t : ℝ) (ht : t ∈ Icc 0 d.T) : c t * d.rateFactor c t = d.g t := by
    rw [← d.rateFactor_congr_ae (e₀.symm.trans he) ht]
    change d.bandUpdate b₀ t * d.rateFactor b₀ t = d.g t
    rw [bandUpdate, piecewise_eq_of_mem _ _ _ ht, update, div_mul_cancel₀ _ (hF t ht).ne']
  exact ⟨c, hc, he, fun t ht => d.mem_band_of_market_rate hc hcPos hcEq ht, hcEq⟩

/-- The positive Volterra equation on bounded measurable classes has
a solution, and any nonnegative measurable solution satisfies the exact
same identity almost everywhere. -/
theorem exists_market_rate_with_ae_uniqueness :
    ∃ b : ℝ → ℝ, Measurable b ∧ (∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper) ∧
      (∀ t ∈ Icc 0 d.T, b t * d.rateFactor b t = d.g t) ∧
      (∀ c : ℝ → ℝ, Measurable c →
        (∀ᵐ t ∂volume.restrict (Ioc 0 d.T), 0 ≤ c t) →
        (∀ᵐ t ∂volume.restrict (Ioc 0 d.T), c t * d.rateFactor c t = d.g t) →
        c =ᵐ[volume.restrict (Ioc 0 d.T)] b) := by
  obtain ⟨b,hb,hbBand,hbEq⟩ := d.exists_measurable_market_rate
  refine ⟨b,hb,hbBand,hbEq,?_⟩
  intro c hc hPos hEq
  obtain ⟨c',hc',he,hcBand,hcEq⟩ := d.exists_representative_market_rate_of_ae hc hPos hEq
  refine he.trans ?_
  have hSame := d.eqOn_of_market_rate_eq hc' hb
    (fun s hs => d.bLower_pos.le.trans (hcBand s hs).1)
    (fun s hs => d.bLower_pos.le.trans (hbBand s hs).1) hcEq hbEq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hSame ⟨ht.1.le, ht.2⟩

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
