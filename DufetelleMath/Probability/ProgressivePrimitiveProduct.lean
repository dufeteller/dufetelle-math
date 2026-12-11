import DufetelleMath.Analysis.IntervalPrimitiveProduct
import DufetelleMath.Probability.ProgressiveTimeIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pathwise continuity and the product rule for time primitives on a finite horizon. -/

open MeasureTheory Set Filter
open scoped Topology

namespace DufetelleMath.Probability

/-- The Lebesgue time primitive of an interval-indexed process. -/
noncomputable def progressivePrimitive {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U : Icc a b → Ω → ℝ) (t : Icc a b) (u : Ω) : ℝ :=
  ∫ s in Ioc a t.1, progressiveRealExtension hab U s u

theorem progressivePrimitive_continuous {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U : Icc a b → Ω → ℝ) (u : Ω)
    (hi : IntegrableOn (fun s => progressiveRealExtension hab U s u) (Ioc a b)) :
    Continuous (fun t => progressivePrimitive hab U t u) := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi
  have hc : ContinuousOn (fun t => ∫ s in a..t, progressiveRealExtension hab U s u) (Icc a b) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hI (a := a) left_mem_uIcc
  convert hc.comp_continuous continuous_subtype_val (fun t => t.2) using 1
  funext t
  exact (intervalIntegral.integral_of_le t.2.1).symm

theorem progressivePrimitive_product {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U V : Icc a b → Ω → ℝ) (u : Ω) (t : Icc a b)
    (hU : IntegrableOn (fun s => progressiveRealExtension hab U s u) (Ioc a b))
    (hV : IntegrableOn (fun s => progressiveRealExtension hab V s u) (Ioc a b)) :
    progressivePrimitive hab U t u * progressivePrimitive hab V t u =
      ∫ s in Ioc a t.1,
        progressiveRealExtension hab (progressivePrimitive hab U) s u * progressiveRealExtension hab V s u +
        progressiveRealExtension hab (progressivePrimitive hab V) s u * progressiveRealExtension hab U s u := by
  have hs : Ioc a t.1 ⊆ Ioc a b := Ioc_subset_Ioc le_rfl t.2.2
  have hp := DufetelleMath.Analysis.setIntegral_primitive_product t.2.1
    (hU.mono_set hs) (hV.mono_set hs)
  refine hp.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
  have he : (projIcc a b hab s).1 = s :=
    congrArg Subtype.val (projIcc_of_mem hab ⟨hst.1.le, hst.2.trans t.2.2⟩)
  simp only [progressiveRealExtension, progressivePrimitive, he]

end DufetelleMath.Probability
