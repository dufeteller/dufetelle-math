import DufetelleMath.MathematicalFinance.ThresholdResetPutMarks
import Foundations.Analysis.WeightedBorelMarks

/-! Control of the first reset mark using a left exponential moment of the pivot state. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The first mark can trade an exponential tilt in log-price against decay in the layer. -/
theorem thresholdResetPutFirstMark_le_tilt {a : ℝ} (ha : a ≤ 1) (B u x : ℝ) :
    |thresholdResetPutFirstMark B u x| ≤ Real.exp (a*u)*Real.exp (-a*x) := by
  by_cases hx : x ∈ Icc u B
  · rw [thresholdResetPutFirstMark,indicator_of_mem hx,abs_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx.1)])
  · rw [thresholdResetPutFirstMark,indicator_of_notMem hx,abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- An exponentially tilted pivot state controls the norm of the first marked state at every layer. -/
theorem exists_memLp_thresholdResetPutFirstMark_tilt_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a : ℝ} (ha : a ≤ 1) (B u : ℝ) {x : Ω → ℝ} (hx : Measurable x)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hTilt : MemLp (fun p => Real.exp (-a*x p)*f p) 2 μ) :
    ∃ hMark : MemLp (fun p => thresholdResetPutFirstMark B u (x p)*f p) 2 μ,
      ‖hMark.toLp _‖ ≤ Real.exp (a*u)*‖hTilt.toLp _‖ := by
  let M (p : Ω) := thresholdResetPutFirstMark B u (x p)*f p
  let V (p : Ω) := Real.exp (-a*x p)*f p
  let C := Real.exp (a*u)
  have hM : AEStronglyMeasurable M μ := by
    have hMark : Measurable (thresholdResetPutFirstMark B u) :=
      ((measurable_const.sub measurable_id).exp).indicator measurableSet_Icc
    exact (hMark.comp hx).aestronglyMeasurable.mul hf
  have hPoint (p : Ω) : ‖M p‖ ≤ C*‖V p‖ := by
    rw [show M p = thresholdResetPutFirstMark B u (x p)*f p from rfl, norm_mul,
      show V p = Real.exp (-a*x p)*f p from rfl,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (thresholdResetPutFirstMark_le_tilt ha B u (x p)) (norm_nonneg _)
  have hMark : MemLp M 2 μ := (hTilt.norm.const_mul C).mono' hM (Eventually.of_forall hPoint)
  refine ⟨hMark,?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hM (Eventually.of_forall hPoint) 2
  have ht : ENNReal.ofReal C * eLpNorm V 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTilt.eLpNorm_ne_top
  have hr := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← eLpNorm_congr_ae (MemLp.coeFn_toLp hMark),← eLpNorm_congr_ae (MemLp.coeFn_toLp hTilt),
    ← Lp.norm_def,← Lp.norm_def] at hr
  exact hr

end DufetelleMath.MathematicalFinance
