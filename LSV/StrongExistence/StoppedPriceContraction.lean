/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothAbsoluteComparison
import LSV.StrongExistence.ContinuousClockDensitySums
import LSV.StrongExistence.ContinuousMartingaleExpectedTaylor
import LSV.StrongExistence.PositiveTimeContraction
import LSV.LocalizedVariableBracketStepEnergy
import LSV.LocalizedPredictableAverages

/-! Itô's formula in expectation and the absolute-distance contraction
for a stopped difference with an integrable bracket density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues

/-- The expected change of a smooth test of a bounded continuous martingale
is exactly one half the integrated curvature against its bracket density. -/
theorem bounded_martingale_ito_expectation
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (D : Icc (0 : ℝ) d.T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hD : Martingale D ℱ μ)
    (hQ : Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hc : ∀ ω, Continuous (D · ω)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |D t ω| ≤ R) (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) :
    (∫ ω, f (D t ω) ∂μ) - (∫ ω, f (D s ω) ∂μ) =
      (∫ w : Ω × ℝ, deriv (deriv f) (D (scalarTimeClamp d.T hT w.2) w.1) * q w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val))) / 2 := by
  let G := fun u ω => deriv (deriv f) (D u ω) / 2
  have hdf : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have hf'' := hdf.continuous_deriv (by norm_num)
  have hG := hf''.div_const 2
  have hp := hD.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hDm := d.progressiveRealExtension_measurable hT ℱ D hp
  have hd : Measurable (fun w : Icc (0 : ℝ) d.T × Ω => D w.1 w.2) := by
    have hmap : Measurable (fun w : Icc (0 : ℝ) d.T × Ω => (w.1.val, w.2)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    have hh := hDm.comp hmap
    convert hh using 1
    funext w
    have he : scalarTimeClamp d.T hT w.1.val = w.1 :=
      Subtype.ext (scalarTimeClamp_value d.T hT w.1.val w.1.property)
    simp only [Function.comp_apply, progressiveRealExtension, he]
  obtain ⟨L, hL⟩ := ((isCompact_Icc (a := -R) (b := R)).image hG).isBounded.exists_norm_le
  have hB : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ L := hb.mono (fun ω h u => hL _ ⟨D u ω, abs_le.mp (h u), rfl⟩)
  have h₁ := tendsto_expected_clock_density_sums hT μ s t hst G q (hG.measurable.comp hd) hqm hqi
    (ae_of_all _ (fun ω => hG.comp (hc ω))) L hB
  have h₂ := bounded_martingale_expected_weighted_clock_sums μ ℱ D (d.bracketDensityPrimitive q)
    hD hQ (ae_of_all _ hc) R hR hb s t hst f hf
  have h₁' : Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1),
      deriv (deriv f) (D (uniformIntervalSubdivision s t hst n k) ω) *
        (d.bracketDensityPrimitive q (uniformIntervalSubdivision s t hst n (k+1)) ω -
          d.bracketDensityPrimitive q (uniformIntervalSubdivision s t hst n k) ω) / 2 ∂μ)
      atTop (𝓝 ((∫ w : Ω × ℝ, deriv (deriv f) (D (scalarTimeClamp d.T hT w.2) w.1) * q w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val))) / 2)) := by
    simpa only [G, div_mul_eq_mul_div, integral_div, bracketDensityPrimitive] using h₁
  exact tendsto_nhds_unique h₂ h₁'

/-- Under the integrable linear bound for the bracket density in (15.11),
a stopped price difference contracts in expected absolute value. -/
theorem stopped_price_difference_contracts
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (D : Icc (0 : ℝ) d.T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hD : Martingale D ℱ μ)
    (hQ : Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hc : ∀ ω, Continuous (D · ω)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |D t ω| ≤ R) (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t)
    (G : Ω × ℝ → ℝ) (hGi : Integrable G (μ.prod (volume.restrict (Ioc s.val t.val))))
    (hG : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)),
      0 ≤ q w.2 w.1 ∧ q w.2 w.1 ≤ |D (scalarTimeClamp d.T hT w.2) w.1| * G w ∧ 0 ≤ G w) :
    (∫ ω, |D t ω| ∂μ) ≤ ∫ ω, |D s ω| ∂μ := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDm : Measurable (fun w : Ω × ℝ => D (scalarTimeClamp d.T hT w.2) w.1) :=
    (d.progressiveRealExtension_measurable hT ℱ D
    (hD.stronglyAdapted.isStronglyProgressive_of_continuous hc)).comp measurable_swap
  apply integral_abs_le_of_smoothAbsolute_comparison μ (μ.prod (volume.restrict (Ioc s.val t.val)))
    (D t) (D s) (hD.integrable t) (hD.integrable s)
    (fun w => D (scalarTimeClamp d.T hT w.2) w.1) (fun w => q w.2 w.1) G hDm hqm hGi hG ε hε hεlim
  intro n
  have he := d.bounded_martingale_ito_expectation hT μ ℱ D q hD hQ hqm hqi hc R hR hb s t hst
    (smoothAbsolute (ε n)) (smoothAbsolute_contDiff_order (ε n) (hε n) 3)
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _) |>.le

/-- Positive-time bracket bounds suffice for an initially zero stopped
difference. The limit at zero requires continuity and boundedness. -/
theorem stopped_price_difference_ae_eq_zero
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (D : Icc (0 : ℝ) d.T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hD : Martingale D ℱ μ)
    (hQ : Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hc : ∀ ω, Continuous (D · ω)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |D t ω| ≤ R) (h0 : ∀ᵐ ω ∂μ, D ⟨0, le_rfl, hT⟩ ω = 0)
    (hG : ∀ s t : Icc (0 : ℝ) d.T, 0 < s.val → s ≤ t → ∃ G : Ω × ℝ → ℝ,
      Integrable G (μ.prod (volume.restrict (Ioc s.val t.val))) ∧
      ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)),
        0 ≤ q w.2 w.1 ∧ q w.2 w.1 ≤ |D (scalarTimeClamp d.T hT w.2) w.1| * G w ∧ 0 ≤ G w) :
    ∀ᵐ ω ∂μ, ∀ t, D t ω = 0 := by
  let X : Ω → C(Icc (0 : ℝ) d.T, ℝ) := fun ω => ⟨fun t => D t ω, hc ω⟩
  have hX : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hD.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have he := continuous_paths_ae_eq_of_positive_time_contraction μ hT X (fun _ => 0) hX
    measurable_const h0 (fun _ => R) (integrable_const R)
    (hb.mono (fun _ h t => by simpa only [X, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_zero] using h t))
    (fun s t hs hst => by
      obtain ⟨G, hGi, hG⟩ := hG s t hs hst
      simpa only [X, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_zero] using
        d.stopped_price_difference_contracts hT μ ℱ D q hD hQ hqm hqi hc R hR hb s t hst G hGi hG)
  exact he.mono (fun ω h t => congrArg (fun u : C(Icc (0 : ℝ) d.T, ℝ) => u t) h)

end LSV.OriginalLSVCoefficientValues
