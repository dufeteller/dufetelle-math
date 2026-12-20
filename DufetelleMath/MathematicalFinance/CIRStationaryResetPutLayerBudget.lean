import DufetelleMath.MathematicalFinance.CIRStationaryTiltedGlobalPivot
import DufetelleMath.MathematicalFinance.ThresholdResetPutTiltedPivot

/-! From uniformly local stationary CIR states to reset-put layer bounds. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The uniform price-band budget of a stationary CIR state gives a decaying bound
for the norm of the first reset-put mark in the physical pivot. -/
theorem exists_memLp_cirStationaryResetPutFirstMark_le_of_band_bound {b a ν rate : ℝ}
    (hb : 1 ≤ b) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hab : 2*a < b) (hν : 0 < ν) (hr : 0 < rate)
    (K layer : ℝ) (u : ℝ × ℝ → ℝ) (hu : Measurable u) {B : ℝ≥0∞} (hB₀ : B ≠ ∞)
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ∫⁻ y,
      ENNReal.ofReal ((u (x,y))^2) ∂gammaMeasure ν rate) ≤ B) :
    ∃ hMark : MemLp (fun z : ℝ × ℝ => thresholdResetPutFirstMark K layer z.1*u z) 2
        (cirStationaryInitialTraceLaw b ν rate),
      ‖hMark.toLp _‖ ≤ Real.exp (a*layer)*
        Real.sqrt (Real.exp (b+2*a)*B.toReal*(∫ x, cirStationaryTiltedPriceDensity b a x)) := by
  obtain ⟨hTilt,hBudget⟩ := exists_memLp_cirStationaryInitialTraceLaw_tilt_of_band_bound hb ha hab hν hr u hu hB₀ hB
  obtain ⟨hMark,hMarkBudget⟩ := exists_memLp_thresholdResetPutFirstMark_tilt_bound ha₁ K layer
    measurable_fst hu.aestronglyMeasurable hTilt
  have hB : 0 ≤ Real.exp (b+2*a)*B.toReal*(∫ x, cirStationaryTiltedPriceDensity b a x) :=
    (sq_nonneg _).trans hBudget
  have h := (Real.le_sqrt (norm_nonneg _) hB).mpr hBudget
  exact ⟨hMark,hMarkBudget.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)⟩

/-- The same reset-put norm budget holds for vector-valued states, in particular on a complex market line. -/
theorem exists_memLp_cirStationaryResetPutFirstMark_smul_le_of_band_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b a ν rate : ℝ}
    (hb : 1 ≤ b) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hab : 2*a < b) (hν : 0 < ν) (hr : 0 < rate)
    (K layer : ℝ) (u : ℝ × ℝ → E) (hu : StronglyMeasurable u) {B : ℝ≥0∞} (hB₀ : B ≠ ∞)
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ∫⁻ y,
      ENNReal.ofReal (‖u (x,y)‖^2) ∂gammaMeasure ν rate) ≤ B) :
    ∃ hMark : MemLp (fun z : ℝ × ℝ => thresholdResetPutFirstMark K layer z.1 • u z) 2
        (cirStationaryInitialTraceLaw b ν rate),
      ‖hMark.toLp _‖ ≤ Real.exp (a*layer)*
        Real.sqrt (Real.exp (b+2*a)*B.toReal*(∫ x, cirStationaryTiltedPriceDensity b a x)) := by
  let μ := cirStationaryInitialTraceLaw b ν rate
  let f (z : ℝ × ℝ) := thresholdResetPutFirstMark K layer z.1
  let g (z : ℝ × ℝ) := f z • u z
  have hφ : Measurable (thresholdResetPutFirstMark K layer) :=
    ((measurable_const.sub measurable_id).exp).indicator measurableSet_Icc
  have hg : AEStronglyMeasurable g μ := (hφ.comp measurable_fst).aestronglyMeasurable.smul hu.aestronglyMeasurable
  have hf (z : ℝ × ℝ) : 0 ≤ f z :=
    indicator_nonneg (s := Icc layer K) (fun x _ => (Real.exp_pos (layer-x)).le) z.1
  have he (z : ℝ × ℝ) : ‖g z‖ = f z*‖u z‖ := by rw [show g z = f z • u z from rfl,norm_smul,Real.norm_of_nonneg (hf z)]
  obtain ⟨hNorm,hBound⟩ := exists_memLp_cirStationaryResetPutFirstMark_le_of_band_bound hb ha ha₁ hab hν hr K layer
    (fun z => ‖u z‖) hu.norm.measurable hB₀ hB
  have hNorm' : MemLp (fun z => ‖g z‖) 2 μ := (memLp_congr_ae (ae_of_all μ he)).mpr hNorm
  have hMark := (memLp_norm_iff hg).mp hNorm'
  refine ⟨hMark,?_⟩
  have hEq : ‖hMark.toLp g‖ = ‖hNorm.toLp _‖ := by
    simp only [Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [hMark.coeFn_toLp,hNorm.coeFn_toLp] with z h₀ h₁
    rw [h₀,h₁,he,Real.norm_of_nonneg (mul_nonneg (hf z) (norm_nonneg _))]
  exact hEq.le.trans hBound

end DufetelleMath.MathematicalFinance
