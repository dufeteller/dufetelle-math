import Foundations.Probability.InverseMomentAveraging
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Moment bounds for nonnegative time averages. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

/-- Jensen and Fubini transfer a uniform moment bound on the slices of
a nonnegative process to its pathwise time average. -/
theorem integral_rpow_interval_average_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b)
    (V : ℝ → Ω → ℝ) (hV : Measurable (Function.uncurry V)) (hPos : ∀ t ω, 0 ≤ V t ω)
    (hVi : Integrable (Function.uncurry V) ((volume.restrict (Ioc a b)).prod μ))
    {q M : ℝ} (hq : 1 ≤ q)
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (fun ω => (V t ω)^q) μ ∧ (∫ ω, (V t ω)^q ∂μ) ≤ M) :
    let H := fun ω => (∫ t in a..b, V t ω)/(b-a)
    Integrable (fun ω => (H ω)^q) μ ∧ (∫ ω,(H ω)^q ∂μ) ≤ M := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let Δ := b-a
  let H := fun ω => (∫ t, V t ω ∂ν)/Δ
  let Q := fun t ω => (V t ω)^q
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hν : ν.real univ = Δ := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal hΔ.le]
  have hQM : Measurable (Function.uncurry Q) := hV.pow_const _
  have hQ₀ (t : ℝ) (ω : Ω) : 0 ≤ Q t ω := Real.rpow_nonneg (hPos t ω) _
  have hQ : Integrable (Function.uncurry Q) (ν.prod μ) := by
    apply (integrable_prod_iff hQM.aestronglyMeasurable).2
    refine ⟨hSlice.mono fun _ h => h.1,?_⟩
    apply (integrable_const M).mono' hQM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hSlice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (hQ₀ t ω))).le.trans ht.2
  have hPathI := ((integrable_prod_iff' hV.aestronglyMeasurable).1 hVi).1
  have hPathQ := ((integrable_prod_iff' hQM.aestronglyMeasurable).1 hQ).1
  have hH : ∀ᵐ ω ∂μ, (H ω)^q ≤ (∫ t,Q t ω ∂ν)/Δ := by
    filter_upwards [hPathI,hPathQ] with ω hi hqi
    have hJ := (convexOn_rpow hq).map_set_average_le
      ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn)
      isClosed_Ici (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr hΔ).ne')
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (ae_of_all _ fun t => hPos t ω) hi hqi
    simpa only [H,Q,ν,Δ,average_eq,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal hΔ.le,
      smul_eq_mul,div_eq_mul_inv,mul_comm] using hJ
  have hHM : Measurable H :=
    (hV.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.div_const Δ
  have hQI : Integrable (fun ω => (∫ t,Q t ω ∂ν)/Δ) μ := hQ.integral_prod_right.div_const _
  have hHI : Integrable (fun ω => (H ω)^q) μ := hQI.mono' (hHM.pow_const _).aestronglyMeasurable (by
    filter_upwards [hH] with ω hw
    have hnn : 0 ≤ H ω := div_nonneg (integral_nonneg (fun t => hPos t ω)) hΔ.le
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)])
  have hM : (∫ t, ∫ ω,Q t ω ∂μ ∂ν) ≤ Δ*M := by
    have hi := integral_mono_ae hQ.integral_prod_left (integrable_const M) (hSlice.mono fun _ h => h.2)
    simpa only [Function.uncurry,integral_const,hν,smul_eq_mul] using hi
  have hB : (∫ ω,(H ω)^q ∂μ) ≤ M := by
    refine (integral_mono_ae hHI hQI hH).trans ?_
    rw [integral_div,← integral_integral_swap hQ]
    exact (div_le_iff₀ hΔ).2 (hM.trans_eq (mul_comm _ _))
  simpa only [H,ν,Δ,intervalIntegral.integral_of_le hab.le] using And.intro hHI hB

end DufetelleMath.Probability
