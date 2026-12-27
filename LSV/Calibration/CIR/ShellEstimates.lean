/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShellCost

/-!
# Moment bounds for the mollified gradient and the commutator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}


theorem convolution_integrable {μ : Measure ℝ} {a : ℝ → ℝ} (hc : Continuous k)
    (hk : HasCompactSupport k) (hi : Integrable a μ) (x : ℝ) :
    Integrable (fun y => k (x-y)*a y) μ := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hc
  exact hi.bdd_mul ((hc.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable)
    (ae_of_all _ fun _ => hM _)

theorem large_bound (hδ : 0 < δ)
    (hi : Integrable (fun y => source q (t,y)) (Q t : Measure ℝ)) (x : ℝ) :
    large δ q (t,x)^2 ≤ 16*base δ Q (t,x)*expense δ q (t,x) := by
  let K (y : ℝ) := kernel δ (x-y)*1
  let A (y : ℝ) := shell δ (x-y)*source q (t,y)
  let B (y : ℝ) := lobe δ (x-y)*size q (t,y)
  have hk : Integrable K (Q t : Measure ℝ) :=
    convolution_integrable (kernel_smooth δ).continuous (kernel_compact hδ) (integrable_const _) x
  have ha : Integrable A (Q t : Measure ℝ) :=
    convolution_integrable (shell_continuous δ) (shell_compact hδ) hi x
  have mb : Measurable B := ((lobe_continuous δ).measurable.comp
    (measurable_const.sub measurable_id)).mul
      ((size_measurable q).comp (measurable_const.prodMk measurable_id))
  have hh := (integral_product_bound hk (ha.const_mul 16) mb.aestronglyMeasurable (by
    filter_upwards with y
    have hu := kernel_nonneg hδ (x-y)
    have hv := hu.trans (shell_bounds hδ (x-y)).1
    have hw := source_pos q (t,y)
    refine ⟨mul_nonneg hu zero_le_one,mul_nonneg (by norm_num) (mul_nonneg hv hw),?_⟩
    unfold B K A
    rw [mul_pow]
    exact (mul_le_mul (lobe_bounds hδ _).2 (size_bounds q _).1 (sq_nonneg _)
      (by positivity)).trans_eq (by ring))).2
  rw [integral_const_mul] at hh
  rw [← mul_assoc,mul_comm _ (16:ℝ)] at hh
  exact hh

theorem small_bound (hδ : 0 < δ)
    (hi : Integrable (fun y => source q (t,y)) (Q t : Measure ℝ)) (x : ℝ) :
    small δ q (t,x)^4 ≤ 8*base δ Q (t,x)^3*expense δ q (t,x) := by
  let K (y : ℝ) := kernel δ (x-y)*1
  let A (y : ℝ) := shell δ (x-y)*source q (t,y)
  let B (y : ℝ) := kernel δ (x-y)*size q (t,y)^2
  have hk : Integrable K (Q t : Measure ℝ) :=
    convolution_integrable (kernel_smooth δ).continuous (kernel_compact hδ) (integrable_const _) x
  have ha : Integrable A (Q t : Measure ℝ) :=
    convolution_integrable (shell_continuous δ) (shell_compact hδ) hi x
  have mk : Measurable (fun y => kernel δ (x-y)) :=
    (kernel_smooth δ).continuous.measurable.comp (measurable_const.sub measurable_id)
  have ms : Measurable (fun y => size q (t,y)) :=
    (size_measurable q).comp (measurable_const.prodMk measurable_id)
  obtain ⟨hb,hh⟩ := integral_product_bound hk (ha.const_mul 8)
    (mk.mul (ms.pow_const 2)).aestronglyMeasurable (by
      filter_upwards with y
      have hu := kernel_nonneg hδ (x-y)
      have hv := hu.trans (shell_bounds hδ (x-y)).1
      have hw := source_pos q (t,y)
      refine ⟨mul_nonneg hu zero_le_one,mul_nonneg (by norm_num) (mul_nonneg hv hw),?_⟩
      simp only [K,A,Pi.mul_apply,mul_pow,← pow_mul]
      exact (mul_le_mul (show kernel δ (x-y)^2 ≤ kernel δ (x-y)*shell δ (x-y) by
        rw [sq]; exact mul_le_mul_of_nonneg_left (shell_bounds hδ _).1 hu)
        (size_bounds q (t,y)).2 (by positivity) (by positivity)).trans_eq (by ring))
  have hh' := (integral_product_bound hk hb (mk.mul ms).aestronglyMeasurable (by
    filter_upwards with y
    have hu := kernel_nonneg hδ (x-y)
    refine ⟨mul_nonneg hu zero_le_one,mul_nonneg hu (sq_nonneg _),?_⟩
    simp only [K,Pi.mul_apply]
    exact le_of_eq (by ring))).2
  rw [integral_const_mul] at hh
  have h₁ : small δ q (t,x)^2 ≤ base δ Q (t,x) * ∫ y, B y ∂(Q t : Measure ℝ) := hh'
  have h₂ : (∫ y, B y ∂(Q t : Measure ℝ))^2 ≤ base δ Q (t,x) * (8*expense δ q (t,x)) := hh
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring)

end Fisher

end
end LSV.Calibration.CIR
