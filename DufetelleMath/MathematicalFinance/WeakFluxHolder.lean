import DufetelleMath.MathematicalFinance.ExactDualFluxDefect
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Hölder control of the exact calibrated quotient remainder without an
essential supremum bound on the denominator. -/

open MeasureTheory
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private theorem lpNorm_mul_le_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] {f g : Ω → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    lpNorm (f*g) r μ ≤ lpNorm f p μ * lpNorm g q μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  simpa only [smul_eq_mul] using
    (eLpNorm_smul_le_mul_eLpNorm (r := r) hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- Two relative differences in L⁸ and the inverse moment ratio in L⁴
control the exact quotient remainder in L². -/
theorem lpNorm_relativeCalibratedVarianceChange_remainder_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k u w : Ω → ℝ)
    (hk : MemLp k 8 μ) (hu : MemLp u 8 μ) (hw : MemLp w 8 μ)
    (hden : ∀ᵐ x ∂μ, 1+w x ≠ 0) (hi : MemLp (fun x => (1+w x)⁻¹) 4 μ) :
    let r := fun x => relativeCalibratedVarianceChange (k x) (u x) (w x) -
      linearCalibratedVarianceChange (k x) (u x) (w x)
    MemLp r 2 μ ∧ lpNorm r 2 μ ≤
      (lpNorm k 8 μ + lpNorm w 8 μ) * (lpNorm u 8 μ + lpNorm w 8 μ) * lpNorm (fun x => (1+w x)⁻¹) 4 μ := by
  intro r
  let i := fun x => (1+w x)⁻¹
  have hEq : r =ᵐ[μ] ((k-w)*(u-w))*i := by
    filter_upwards [hden] with x hx
    change relativeCalibratedVarianceChange (k x) (u x) (w x) - linearCalibratedVarianceChange (k x) (u x) (w x) =
      ((k x-w x)*(u x-w x))*(1+w x)⁻¹
    rw [relativeCalibratedVarianceChange_sub_linear (k x) (u x) (w x) hx,div_eq_mul_inv]
  let _ : ENNReal.HolderTriple 8 8 4 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hku : MemLp ((k-w)*(u-w)) 4 μ := (hk.sub hw).mul (hu.sub hw)
  have hr : MemLp (((k-w)*(u-w))*i) 2 μ := hku.mul hi
  refine ⟨hr.ae_eq hEq.symm,?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq, toReal_eLpNorm]
  calc
    _ ≤ lpNorm ((k-w)*(u-w)) 4 μ * lpNorm i 4 μ := lpNorm_mul_le_holder hku hi
    _ ≤ (lpNorm (k-w) 8 μ * lpNorm (u-w) 8 μ) * lpNorm i 4 μ :=
      mul_le_mul_of_nonneg_right (lpNorm_mul_le_holder (hk.sub hw) (hu.sub hw)) lpNorm_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (lpNorm_sub_le hk (by norm_num)) (lpNorm_sub_le hu (by norm_num)) lpNorm_nonneg
        (add_nonneg lpNorm_nonneg lpNorm_nonneg)) lpNorm_nonneg

private theorem lpNorm_two_le_lpNorm_eight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 8 μ) :
    lpNorm f 2 μ ≤ lpNorm f 8 μ * (μ.real Set.univ) ^ (3/8 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 8) (by norm_num) hf.aestronglyMeasurable
  have he : 1/(2:ℝ≥0∞).toReal - 1/(8:ℝ≥0∞).toReal = (3/8 : ℝ) := by norm_num
  rw [he] at h
  have hmass : (μ Set.univ ^ (3/8 : ℝ)) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ _)).ne
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hmass) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_rpow,toReal_eLpNorm,measureReal_def] using hh

/-- The quotient change itself is square-integrable under the same
hypotheses as its quadratic remainder, with the finite-mass Hölder factor
for the linear part. -/
theorem lpNorm_relativeCalibratedVarianceChange_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (k u w : Ω → ℝ)
    (hk : MemLp k 8 μ) (hu : MemLp u 8 μ) (hw : MemLp w 8 μ)
    (hden : ∀ᵐ x ∂μ, 1 + w x ≠ 0) (hi : MemLp (fun x => (1+w x)⁻¹) 4 μ) :
    let d := fun x => relativeCalibratedVarianceChange (k x) (u x) (w x)
    let B := lpNorm k 8 μ + lpNorm u 8 μ + lpNorm w 8 μ
    MemLp d 2 μ ∧ lpNorm d 2 μ ≤ B*(μ.real Set.univ)^(3/8 : ℝ) +
      (lpNorm k 8 μ + lpNorm w 8 μ) * (lpNorm u 8 μ + lpNorm w 8 μ) * lpNorm (fun x => (1+w x)⁻¹) 4 μ := by
  intro d B
  let z := k+u-w
  let r := d-z
  have hz : MemLp z 8 μ := (hk.add hu).sub hw
  have hEq : d = z+r := by
    funext x
    dsimp only [r]
    rw [Pi.add_apply,Pi.sub_apply]
    ring
  obtain ⟨hr, hrem⟩ := lpNorm_relativeCalibratedVarianceChange_remainder_le k u w hk hu hw hden hi
  have hz₂ : MemLp z 2 μ := hz.mono_exponent (by norm_num)
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact hz₂.add hr
  · have hzB : lpNorm z 8 μ ≤ B := (lpNorm_sub_le (hk.add hu) (by norm_num)).trans
      (add_le_add (lpNorm_add_le (g := u) hk (by norm_num)) (le_refl _))
    rw [hEq]
    exact (lpNorm_add_le (g := r) hz₂ one_le_two).trans
      (add_le_add ((lpNorm_two_le_lpNorm_eight hz).trans (mul_le_mul_of_nonneg_right hzB (by positivity))) hrem)

end DufetelleMath.MathematicalFinance
