import DufetelleMath.MathematicalFinance.GlobalLampertiFixingsDensity
import DufetelleMath.MathematicalFinance.VarianceClockItoFourthNoise

/-! Calendar and elapsed-time occupation and noise on fixing cells. -/

open Filter LSV MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A full fixing cell occupation, computed in the original calendar,
equals its integral in elapsed time. -/
theorem varianceClock_cell_occupation_translate
    {T : ℝ} (hT : 0 ≤ T) (a b : Icc (0 : ℝ) T) (hab : a ≤ b)
    (f : Icc (0 : ℝ) T → ℝ) :
    let shift := varianceClockCellShift a b
    let clamp := projIcc 0 (b.val-a.val) (sub_nonneg.mpr hab)
    (∫ s in Ioc a.val b.val,f (scalarTimeClamp T hT s)) =
      ∫ s in (0 : ℝ)..(b.val-a.val),f (shift (clamp s)) := by
  intro shift clamp
  let t : Icc (0 : ℝ) (b.val-a.val) := ⟨b.val-a.val,sub_nonneg.mpr hab,le_rfl⟩
  have h := varianceClock_cell_prefix_translate hT a b hab f t
  have he : (shift t).val = b.val := by
    change a.val+(b.val-a.val) = b.val
    ring
  change (∫ s in Ioc a.val (min (shift t).val b.val),f (scalarTimeClamp T hT s)) = _ at h
  simpa only [he,min_self] using h

/-- Restricting a centered continuous stochastic path to a fixing cell
does not increase its supremum or its Lᵖ norm. -/
theorem lpNorm_varianceClock_restricted_centered_path_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ} {p : ℝ≥0∞}
    (a b : Icc (0 : ℝ) T) (P : Ω → C(Icc (0 : ℝ) T,ℝ)) (hP : Measurable P) :
    let centered := fun w => P w-ContinuousMap.const _ (P w a)
    let restricted := fun w => (centered w).comp (varianceClockCellShift a b)
    MemLp (fun w => ‖centered w‖) p μ →
    MemLp (fun w => ‖restricted w‖) p μ ∧
      lpNorm (fun w => ‖restricted w‖) p μ ≤ lpNorm (fun w => ‖centered w‖) p μ := by
  intro centered restricted hLp
  have hm : Measurable restricted := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval (varianceClockCellShift a b t)).comp hP).sub
      ((ContinuousMap.measurable_eval a).comp hP)
  have hNorm w : ‖restricted w‖ ≤ ‖centered w‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg (centered w))).mpr
    intro t
    exact (centered w).norm_coe_le_norm (varianceClockCellShift a b t)
  have hDom w : ‖‖restricted w‖‖ ≤ ‖centered w‖ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hNorm w
  exact ⟨hLp.mono' hm.norm.aestronglyMeasurable (ae_of_all _ hDom),lpNorm_mono_real hLp hDom⟩

end DufetelleMath.MathematicalFinance
