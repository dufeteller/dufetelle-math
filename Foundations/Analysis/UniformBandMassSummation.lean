import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Local mass bounds imply a global weighted estimate when the weight
has bounded ratios on unit intervals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A nonnegative integrand with a common mass bound on all price bands
is integrable against any finite-mass weight with a uniform band ratio. -/
theorem lintegral_weighted_le_of_uniform_unit_band_mass
    (p f : ℝ → ℝ≥0∞) {C B : ℝ≥0∞} (hC : C ≠ ∞)
    (hpFinite : (∫⁻ x, p x) ≠ ∞)
    (hp : ∀ k : ℤ, ∀ x ∈ Ico (k : ℝ) ((k : ℝ)+1), ∀ y ∈ Ico (k : ℝ) ((k : ℝ)+1),
      p x ≤ C*p y)
    (hf : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), f x) ≤ B) :
    (∫⁻ x, p x*f x) ≤ C*B*(∫⁻ x, p x) := by
  let band (k : ℤ) := Ico (k : ℝ) ((k : ℝ)+1)
  have hc : ⋃ k, band k = univ := iUnion_Ico_intCast ℝ
  have hb (k : ℤ) : MeasurableSet (band k) := measurableSet_Ico
  have hD : Pairwise (fun i j => Disjoint (band i) (band j)) := pairwise_disjoint_Ico_intCast ℝ
  have hm (k : ℤ) : volume (band k) = 1 := by simp [band,Real.volume_Ico]
  have hmax (k : ℤ) (x : ℝ) (hx : x ∈ band k) : p x ≤ C*(∫⁻ y in band k, p y) := by
    calc
      _ = ∫⁻ y in band k, p x := by rw [lintegral_const,Measure.restrict_apply_univ,hm,mul_one]
      _ ≤ ∫⁻ y in band k, C*p y := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem (hb k)).mono fun y hy => hp k x hx y hy
      _ = _ := lintegral_const_mul' _ _ hC
  have hbnd (k : ℤ) : (∫⁻ x in band k, p x*f x) ≤ C*B*(∫⁻ x in band k, p x) := by
    let d := C*(∫⁻ y in band k, p y)
    calc
      _ ≤ ∫⁻ x in band k, d*f x := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem (hb k)).mono fun x hx => mul_le_mul' (hmax k x hx) le_rfl
      _ ≤ C*B*(∫⁻ x in band k, p x) := by
        have hd : d ≠ ∞ := (ENNReal.mul_lt_top hC.lt_top
          ((setLIntegral_le_lintegral (band k) p).trans_lt hpFinite.lt_top)).ne
        rw [lintegral_const_mul' _ _ hd]
        exact (mul_le_mul' (show d ≤ d from le_rfl) (hf k)).trans_eq (mul_right_comm C _ B)
  calc
    _ = ∫⁻ x in ⋃ k, band k, p x*f x := by rw [hc,Measure.restrict_univ]
    _ ≤ ∑' k, ∫⁻ x in band k, p x*f x := lintegral_iUnion_le _ _
    _ ≤ ∑' k, C*B*(∫⁻ x in band k, p x) := ENNReal.tsum_le_tsum hbnd
    _ = _ := by
      rw [ENNReal.tsum_mul_left,← lintegral_iUnion hb hD,hc,Measure.restrict_univ]

end DufetelleMath.Analysis
