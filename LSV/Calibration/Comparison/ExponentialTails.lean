/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Conditional moments from an exponentially small weighted tail

The input is a bound on the integral of `V ^ p + V⁻¹` outside a prescribed
band. It is an assumption on the conditional probability measures. The
results here extract localized moments, control the distance of the
conditional mean from its initial value, and give a smaller time interval
on which the mean is bounded away from zero.

The family theorem allows arbitrary indices, for example time and log price
with their joint measure. No construction of conditional measures or proof
of the assumed tail estimate for an SDE is part of this module.
-/

open MeasureTheory Set

namespace LSV.Calibration.Comparison

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The weighted tail assumption at one fixed section of the conditional
law. The weight need only be known to be integrable on the indicated set. -/
structure LocalizedTailEstimate (μ : Measure Ω) (V : Ω → ℝ) (p y₀ ε B : ℝ) : Prop where
  measurable : Measurable V
  positive : ∀ᵐ w ∂μ, 0 < V w
  exponent : 1 ≤ p
  radius_nonneg : 0 ≤ ε
  radius_lt : ε < y₀
  tail_integrable :
    IntegrableOn (fun w => V w ^ p + (V w)⁻¹) {w | ε < |V w - y₀|} μ
  tail_bound : (∫ w in {w | ε < |V w - y₀|}, V w ^ p + (V w)⁻¹ ∂μ) ≤ B

namespace LocalizedTailEstimate

variable {V : Ω → ℝ} {p y₀ ε B : ℝ} (h : LocalizedTailEstimate μ V p y₀ ε B)

private theorem power_le_weight {z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r) (hrp : r ≤ p) :
    z ^ r ≤ z ^ p + z⁻¹ := by
  rcases le_total z 1 with hle | hge
  · exact (Real.rpow_le_one hz.le hle hr).trans <|
      ((one_le_inv₀ hz).mpr hle).trans (le_add_of_nonneg_left (Real.rpow_nonneg hz.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le hge hrp).trans <|
      le_add_of_nonneg_right (inv_nonneg.mpr hz.le)

variable [IsProbabilityMeasure μ]

include h

private theorem localize {g : Ω → ℝ} {L K : ℝ} (hg : Measurable g)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hn : ∀ᵐ w ∂μ, 0 ≤ g w)
    (hin : ∀ᵐ w ∂μ, |V w - y₀| ≤ ε → g w ≤ L)
    (hout : ∀ᵐ w ∂μ, g w ≤ K * (V w ^ p + (V w)⁻¹)) :
    Integrable g μ ∧ (∫ w in {w | ε < |V w - y₀|}, g w ∂μ) ≤ K * B ∧
      (∫ w, g w ∂μ) ≤ L + K * B := by
  let T := {w | ε < |V w - y₀|}
  let W := fun w => V w ^ p + (V w)⁻¹
  have hm : MeasurableSet T := by
    have habs : Measurable (fun w => |V w - y₀|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (h.measurable.sub (measurable_const (a := y₀))).norm
    exact measurableSet_lt measurable_const habs
  have hw : Integrable (T.indicator W) μ := h.tail_integrable.integrable_indicator hm
  have hk : Integrable (fun w => K * T.indicator W w) μ := hw.const_mul K
  have ht : (∫ w, K * T.indicator W w ∂μ) ≤ K * B := by
    rw [integral_const_mul, integral_indicator hm]
    exact mul_le_mul_of_nonneg_left h.tail_bound hK
  have hi : Integrable (fun w => L + K * T.indicator W w) μ :=
    (integrable_const L).add hk
  have hdom : ∀ᵐ w ∂μ, g w ≤ L + K * T.indicator W w := by
    filter_upwards [hin, hout] with w hinner houter
    by_cases hw' : w ∈ T
    · rw [indicator_of_mem hw']
      exact houter.trans (le_add_of_nonneg_left hL)
    · rw [indicator_of_notMem hw', mul_zero, add_zero]
      exact hinner (le_of_not_gt hw')
  have hgi : Integrable g μ := by
    refine hi.mono' hg.aestronglyMeasurable ?_
    filter_upwards [hdom, hn] with w hd hpos
    rwa [Real.norm_eq_abs, abs_of_nonneg hpos]
  refine ⟨hgi, ?_, ?_⟩
  · rw [← integral_indicator hm]
    refine le_trans (integral_mono_ae (hgi.indicator hm) hk ?_) ht
    filter_upwards [hout] with w houter
    by_cases hw' : w ∈ T
    · simpa only [indicator_of_mem hw', W] using houter
    · simp [indicator_of_notMem hw']
  · have hle := integral_mono_ae hgi hi hdom
    rw [integral_add (integrable_const L) hk] at hle
    simpa using hle.trans (add_le_add_right ht _)

/-- Every nonnegative power through `p` has the same tail bound. At power
zero this also bounds the conditional probability of leaving the band. -/
theorem power_estimates {r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) :
    Integrable (fun w => V w ^ r) μ ∧
      (∫ w in {w | ε < |V w - y₀|}, V w ^ r ∂μ) ≤ B ∧
      (∫ w, V w ^ r ∂μ) ≤ (y₀ + ε) ^ r + B := by
  have hy : 0 < y₀ := h.radius_nonneg.trans_lt h.radius_lt
  have hL := Real.rpow_nonneg (add_nonneg hy.le h.radius_nonneg) r
  suffices hh : Integrable (fun w => V w ^ r) μ ∧
      (∫ w in {w | ε < |V w - y₀|}, V w ^ r ∂μ) ≤ 1 * B ∧
      (∫ w, V w ^ r ∂μ) ≤ (y₀ + ε) ^ r + 1 * B by simpa only [one_mul] using hh
  refine h.localize (h.measurable.pow_const r) hL zero_le_one ?_ ?_ ?_
  · filter_upwards [h.positive] with w hw
    exact Real.rpow_nonneg hw.le r
  · filter_upwards [h.positive] with w hw
    intro he
    exact Real.rpow_le_rpow hw.le (by linarith [(abs_le.mp he).2]) hr
  · filter_upwards [h.positive] with w hw
    rw [one_mul]
    exact power_le_weight hw hr hrp

/-- The first moment is finite, including for multipliers with no uniform
positive lower or upper bound. -/
theorem first_moment_estimates :
    Integrable V μ ∧
      (∫ w in {w | ε < |V w - y₀|}, V w ∂μ) ≤ B ∧
      (∫ w, V w ∂μ) ≤ y₀ + ε + B := by
  simpa only [Real.rpow_one] using h.power_estimates zero_le_one h.exponent

/-- The reciprocal is also integrable with a localized bound. -/
theorem inverse_estimates :
    Integrable (fun w => (V w)⁻¹) μ ∧
      (∫ w in {w | ε < |V w - y₀|}, (V w)⁻¹ ∂μ) ≤ B ∧
      (∫ w, (V w)⁻¹ ∂μ) ≤ (y₀ - ε)⁻¹ + B := by
  have hd : 0 < y₀ - ε := sub_pos.mpr h.radius_lt
  suffices hh : Integrable (fun w => (V w)⁻¹) μ ∧
      (∫ w in {w | ε < |V w - y₀|}, (V w)⁻¹ ∂μ) ≤ 1 * B ∧
      (∫ w, (V w)⁻¹ ∂μ) ≤ (y₀ - ε)⁻¹ + 1 * B by simpa only [one_mul] using hh
  refine h.localize h.measurable.inv (inv_nonneg.mpr hd.le) zero_le_one ?_ ?_ ?_
  · filter_upwards [h.positive] with w hw
    exact inv_nonneg.mpr hw.le
  · filter_upwards with w
    intro he
    exact inv_anti₀ hd (by linarith [(abs_le.mp he).1])
  · filter_upwards [h.positive] with w hw
    rw [one_mul]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hw.le p)

/-- Centered moments up to and including `p` have an explicit inside-band
contribution and an exponentially small remainder when `B` is exponential. -/
theorem centered_power_estimates {r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) :
    Integrable (fun w => |V w - y₀| ^ r) μ ∧
      (∫ w in {w | ε < |V w - y₀|}, |V w - y₀| ^ r ∂μ) ≤ (1 + y₀ ^ r) * B ∧
      (∫ w, |V w - y₀| ^ r ∂μ) ≤ ε ^ r + (1 + y₀ ^ r) * B := by
  have hy : 0 < y₀ := h.radius_nonneg.trans_lt h.radius_lt
  have hyr := Real.rpow_nonneg hy.le r
  have habs : Measurable (fun w => |V w - y₀|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (h.measurable.sub (measurable_const (a := y₀))).norm
  refine h.localize (habs.pow_const r) (Real.rpow_nonneg h.radius_nonneg r)
    (add_nonneg zero_le_one hyr) ?_ ?_ ?_
  · filter_upwards with w
    exact Real.rpow_nonneg (abs_nonneg _) _
  · filter_upwards with w
    intro he
    exact Real.rpow_le_rpow (abs_nonneg _) he hr
  · filter_upwards [h.positive] with w hw
    have hone : 1 ≤ V w ^ p + (V w)⁻¹ := by
      simpa only [Real.rpow_zero] using power_le_weight hw (le_refl 0)
        (zero_le_one.trans h.exponent)
    have hpow : V w ^ r ≤ V w ^ p + (V w)⁻¹ := power_le_weight hw hr hrp
    rcases le_total (V w) y₀ with hle | hge
    · have hsmall : |V w - y₀| ≤ y₀ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hh := Real.rpow_le_rpow (abs_nonneg _) hsmall hr
      exact hh.trans (by nlinarith only [hone, hyr])
    · have hlarge : |V w - y₀| ≤ V w := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hh := Real.rpow_le_rpow (abs_nonneg _) hlarge hr
      exact hh.trans (hpow.trans (by nlinarith only [hone, hyr]))

/-- The conditional mean differs from the initial value by at most the
band radius plus the weighted tail error. -/
theorem mean_distance_le :
    |(∫ w, V w ∂μ) - y₀| ≤ ε + (1 + y₀) * B := by
  have hd : (∫ w, |V w - y₀| ∂μ) ≤ ε + (1 + y₀) * B := by
    simpa only [Real.rpow_one] using
      (h.centered_power_estimates zero_le_one h.exponent).2.2
  have hh : (∫ w, V w - y₀ ∂μ) = (∫ w, V w ∂μ) - y₀ := by
    rw [integral_sub h.first_moment_estimates.1 (integrable_const y₀)]
    simp
  rw [← hh]
  exact abs_integral_le_integral_abs.trans hd

/-- The expected reciprocal localizes around the reciprocal of the initial
value. This is a separate estimate from a bound on the reciprocal of the mean. -/
theorem inverse_mean_distance_le :
    |(∫ w, (V w)⁻¹ ∂μ) - y₀⁻¹| ≤
      ε / ((y₀ - ε) * y₀) + (1 + y₀⁻¹) * B := by
  have hy : 0 < y₀ := h.radius_nonneg.trans_lt h.radius_lt
  have hd : 0 < y₀ - ε := sub_pos.mpr h.radius_lt
  have hyr := inv_nonneg.mpr hy.le
  have habs : Measurable (fun w => |(V w)⁻¹ - y₀⁻¹|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.inv_apply] using
      (h.measurable.inv.sub (measurable_const (a := y₀⁻¹))).norm
  have hinner : ∀ᵐ w ∂μ, |V w - y₀| ≤ ε →
      |(V w)⁻¹ - y₀⁻¹| ≤ ε / ((y₀ - ε) * y₀) := by
    filter_upwards [h.positive] with w hw
    intro he
    have hl : y₀ - ε ≤ V w := by linarith [(abs_le.mp he).1]
    rw [inv_sub_inv hw.ne' hy.ne', abs_div, abs_of_pos (mul_pos hw hy), abs_sub_comm y₀]
    exact (div_le_div_of_nonneg_right he (mul_pos hw hy).le).trans
      (div_le_div_of_nonneg_left h.radius_nonneg (mul_pos hd hy)
        (mul_le_mul_of_nonneg_right hl hy.le))
  have houter : ∀ᵐ w ∂μ,
      |(V w)⁻¹ - y₀⁻¹| ≤ (1 + y₀⁻¹) * (V w ^ p + (V w)⁻¹) := by
    filter_upwards [h.positive] with w hw
    have hone : 1 ≤ V w ^ p + (V w)⁻¹ := by
      simpa only [Real.rpow_zero] using power_le_weight hw (le_refl 0)
        (zero_le_one.trans h.exponent)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (inv_nonneg.mpr hw.le), abs_of_nonneg hyr]
    nlinarith only [mul_le_mul_of_nonneg_left hone hyr, Real.rpow_nonneg hw.le p]
  have hbound := (h.localize habs
    (div_nonneg h.radius_nonneg (mul_pos hd hy).le) (add_nonneg zero_le_one hyr)
    (ae_of_all _ (fun _ => abs_nonneg _)) hinner houter).2.2
  have hh : (∫ w, (V w)⁻¹ - y₀⁻¹ ∂μ) = (∫ w, (V w)⁻¹ ∂μ) - y₀⁻¹ := by
    rw [integral_sub h.inverse_estimates.1 (integrable_const y₀⁻¹)]
    simp
  rw [← hh]
  exact abs_integral_le_integral_abs.trans hbound

end LocalizedTailEstimate

/-- A deterministic cutoff for the exponential error. -/
private theorem exponential_error_le {y₀ ε K c t : ℝ} (hy : 0 < y₀)
    (hK : 0 < K) (hc : 0 < c) (ht : 0 < t)
    (hcut : t ≤ (y₀ / 2 - ε) * c / ((1 + y₀) * K)) :
    ε + (1 + y₀) * (K * Real.exp (-c / t)) ≤ y₀ / 2 := by
  have hp := mul_pos (add_pos zero_lt_one hy) hK
  have he : Real.exp (-c / t) ≤ t / c := by
    rw [neg_div, Real.exp_neg, show t / c = (c / t)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (div_pos hc ht) (by linarith [Real.add_one_le_exp (c / t)])
  rw [← mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left he hp.le
  have hl : ((1 + y₀) * K) * (t / c) ≤ y₀ / 2 - ε := by
    rw [← mul_div_assoc, div_le_iff₀ hc, mul_comm _ t]
    exact (le_div_iff₀ hp).mp hcut
  linarith

/-- A family of conditional laws indexed, for instance, by time and log
price. The conclusion holds on the original band of regular sections. The
last implication supplies a smaller time interval on which the calibrated
mean lies between half and three halves of its initial value.

The tail assumption has a fixed radius. The resulting mean estimate does
not require any uniformity as the radius varies. -/
theorem conditional_localization_of_exponential_tails
    {I : Type*} [MeasurableSpace I] {ν : Measure I}
    {κ : I → Measure Ω} [∀ i, IsProbabilityMeasure (κ i)]
    {V : I → Ω → ℝ} {t x : I → ℝ} {p y₀ x₀ ε K c T d : ℝ}
    (hε : ε < y₀ / 2) (hK : 0 < K) (hc : 0 < c)
    (htail : ∀ᵐ i ∂ν, 0 < t i → t i < T → |x i - x₀| < d →
      LocalizedTailEstimate (κ i) (V i) p y₀ ε (K * Real.exp (-c / t i))) :
    ∀ᵐ i ∂ν, 0 < t i → t i < T → |x i - x₀| < d →
      (∫ w in {w | ε < |V i w - y₀|}, V i w ∂κ i) ≤ K * Real.exp (-c / t i) ∧
      (∫ w in {w | ε < |V i w - y₀|}, (V i w)⁻¹ ∂κ i) ≤ K * Real.exp (-c / t i) ∧
      (∫ w, V i w ^ p ∂κ i) ≤ (y₀ + ε) ^ p + K * Real.exp (-c / t i) ∧
      (∫ w, |V i w - y₀| ^ p ∂κ i) ≤ ε ^ p + (1 + y₀ ^ p) * (K * Real.exp (-c / t i)) ∧
      |(∫ w, (V i w)⁻¹ ∂κ i) - y₀⁻¹| ≤
        ε / ((y₀ - ε) * y₀) + (1 + y₀⁻¹) * (K * Real.exp (-c / t i)) ∧
      |(∫ w, V i w ∂κ i) - y₀| ≤ ε + (1 + y₀) * (K * Real.exp (-c / t i)) ∧
      0 < (y₀ / 2 - ε) * c / ((1 + y₀) * K) ∧
      (t i ≤ (y₀ / 2 - ε) * c / ((1 + y₀) * K) →
        y₀ / 2 ≤ (∫ w, V i w ∂κ i) ∧ (∫ w, V i w ∂κ i) ≤ 3 * y₀ / 2) := by
  filter_upwards [htail] with i hi
  intro ht ht' hx
  have h := hi ht ht' hx
  have hp := zero_le_one.trans h.exponent
  have hy : 0 < y₀ := h.radius_nonneg.trans_lt h.radius_lt
  refine ⟨h.first_moment_estimates.2.1, h.inverse_estimates.2.1,
    (h.power_estimates hp le_rfl).2.2, (h.centered_power_estimates hp le_rfl).2.2,
    h.inverse_mean_distance_le, h.mean_distance_le,
    div_pos (mul_pos (sub_pos.mpr hε) hc) (mul_pos (add_pos zero_lt_one hy) hK), ?_⟩
  intro hcut
  have hd := abs_le.mp (h.mean_distance_le.trans (exponential_error_le hy hK hc ht hcut))
  constructor <;> linarith

end LSV.Calibration.Comparison
