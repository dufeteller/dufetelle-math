/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.EntropyTails
import LSV.EntropyVitali
import LSV.WeightedProducts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace LSV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The reference Gaussian in the book is integrable on the actual plane. -/
def spatialWeight (z : ℝ × ℝ) : ℝ := 1+z.1^2+z.2^2

theorem integrable_spatial_reference : Integrable (fun z : ℝ × ℝ => Real.exp (-spatialWeight z-1)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hh := (hg.mul_prod hg).const_mul (Real.exp (-2))
  convert hh using 1
  funext z
  dsimp [spatialWeight]
  rw [← Real.exp_add,← Real.exp_add]
  congr 1; ring

theorem integrable_time_spatial_reference {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ] :
    Integrable (fun z : Z × (ℝ × ℝ) => Real.exp (-spatialWeight z.2-1)) (κ.prod volume) :=
  integrable_spatial_reference.comp_snd κ


theorem spatialWeight_one_le (z : ℝ × ℝ) : 1 ≤ spatialWeight z := by
  dsimp [spatialWeight]; nlinarith [sq_nonneg z.1,sq_nonneg z.2]

theorem spatialWeight_measurable : Measurable spatialWeight := by
  unfold spatialWeight
  fun_prop

/-- Finite volume of the coercive sublevels is proved for the book's actual
coordinate weight, so it need not be postulated as an extra condition. -/
theorem spatial_sublevel_finite (N : ℕ) :
    IsFiniteMeasure (volume.restrict {z : ℝ × ℝ | spatialWeight z ≤ (N:ℝ)+1}) := by
  let R : ℝ := (N:ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; have hh : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hsubset : {z : ℝ × ℝ | spatialWeight z ≤ R} ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro z hz
    dsimp [spatialWeight] at hz
    have hx : z.1^2 ≤ R^2 := by nlinarith [sq_nonneg z.2]
    have hy : z.2^2 ≤ R^2 := by nlinarith [sq_nonneg z.1]
    exact ⟨abs_le.mp (abs_le_of_sq_le_sq hx (by linarith)),abs_le.mp (abs_le_of_sq_le_sq hy (by linarith))⟩
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubset) ((isCompact_Icc.prod isCompact_Icc).measure_lt_top))

/-- The same finite-sublevel property holds on any finite time interval. -/
theorem time_spatial_sublevel_finite {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ] (N : ℕ) :
    IsFiniteMeasure ((κ.prod volume).restrict
      {z : Z × (ℝ × ℝ) | spatialWeight z.2 ≤ (N:ℝ)+1}) := by
  letI := spatial_sublevel_finite N
  have he : {z : Z × (ℝ × ℝ) | spatialWeight z.2 ≤ (N:ℝ)+1} =
      (Set.univ : Set Z) ×ˢ {z : ℝ × ℝ | spatialWeight z ≤ (N:ℝ)+1} := by ext z; simp
  rw [he,← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  infer_instance


def priceWeight (x : ℝ) : ℝ := 1+x^2

theorem priceWeight_one_le (x : ℝ) : 1 ≤ priceWeight x := by dsimp [priceWeight]; nlinarith [sq_nonneg x]
theorem priceWeight_measurable : Measurable priceWeight := by unfold priceWeight; fun_prop

theorem integrable_price_reference : Integrable (fun x : ℝ => Real.exp (-priceWeight x-1)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  convert hg.const_mul (Real.exp (-2)) using 1
  funext x
  dsimp [priceWeight]
  rw [← Real.exp_add]
  congr 1; ring

theorem price_sublevel_finite (N : ℕ) :
    IsFiniteMeasure (volume.restrict {x : ℝ | priceWeight x ≤ (N:ℝ)+1}) := by
  let R : ℝ := (N:ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; have hh : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hsubset : {x : ℝ | priceWeight x ≤ R} ⊆ Icc (-R) R := by
    intro x hx
    dsimp [priceWeight] at hx
    have hh : x^2 ≤ R^2 := by nlinarith
    exact abs_le.mp (abs_le_of_sq_le_sq hh (by linarith))
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubset) isCompact_Icc.measure_lt_top)

theorem time_price_sublevel_finite {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ] (N : ℕ) :
    IsFiniteMeasure ((κ.prod volume).restrict {z : Z × ℝ | priceWeight z.2 ≤ (N:ℝ)+1}) := by
  letI := price_sublevel_finite N
  have he : {z : Z × ℝ | priceWeight z.2 ≤ (N:ℝ)+1} =
      (Set.univ : Set Z) ×ˢ {x : ℝ | priceWeight x ≤ (N:ℝ)+1} := by ext z; simp
  rw [he,← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  infer_instance

/-- The position moment W² is bounded by the fourth moments already proved
in the book; it is not a new growth assumption. -/
theorem spatialWeight_sq_le_fourth (z : ℝ × ℝ) :
    (spatialWeight z)^2 ≤ 3*(1+z.1^4+z.2^4) := by
  dsimp [spatialWeight]
  nlinarith [sq_nonneg (1-z.1^2),sq_nonneg (1-z.2^2),sq_nonneg (z.1^2-z.2^2)]

/-- Moment conversion for the actual time-space coordinate functions. -/
theorem position_moment_from_fourth {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) (p : Z × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (κ.prod volume))
    (hpp : ∀ᵐ z ∂κ.prod volume, 0 ≤ p z)
    (hx : Integrable (fun z => z.2.1^4*p z) (κ.prod volume))
    (hy : Integrable (fun z => z.2.2^4*p z) (κ.prod volume)) :
    Integrable (fun z => (spatialWeight z.2)^2*p z) (κ.prod volume) ∧
    (∫ z, (spatialWeight z.2)^2*p z ∂κ.prod volume) ≤
      3*((∫ z, p z ∂κ.prod volume)+(∫ z, z.2.1^4*p z ∂κ.prod volume)+(∫ z, z.2.2^4*p z ∂κ.prod volume)) := by
  have hsum : Integrable (fun z => p z+z.2.1^4*p z+z.2.2^4*p z) (κ.prod volume) := (hp.add hx).add hy
  have hmeas : AEStronglyMeasurable (fun z => (spatialWeight z.2)^2*p z) (κ.prod volume) :=
    ((spatialWeight_measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hpoint : ∀ᵐ z ∂κ.prod volume,
      (spatialWeight z.2)^2*p z ≤ 3*(p z+z.2.1^4*p z+z.2.2^4*p z) := by
    filter_upwards [hpp] with z hz
    have hh := mul_le_mul_of_nonneg_right (spatialWeight_sq_le_fourth z.2) hz
    nlinarith
  have hi : Integrable (fun z => (spatialWeight z.2)^2*p z) (κ.prod volume) := by
    apply (hsum.const_mul 3).mono' hmeas
    filter_upwards [hpoint,hpp] with z hz hpz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hpz)] using hz
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hsum.const_mul 3) hpoint
  have h₁ : Integrable (fun z => p z+z.2.1^4*p z) (κ.prod volume) := hp.add hx
  rw [integral_const_mul,integral_add h₁ hy,integral_add hp hx] at hh
  exact hh


theorem priceWeight_sq_le_fourth (x : ℝ) : (priceWeight x)^2 ≤ 2*(1+x^4) := by
  dsimp [priceWeight]
  nlinarith [sq_nonneg (1-x^2)]

theorem price_position_moment_from_fourth {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) (q : Z × ℝ → ℝ)
    (hq : Integrable q (κ.prod volume)) (hpp : ∀ᵐ z ∂κ.prod volume, 0 ≤ q z)
    (hx : Integrable (fun z => z.2^4*q z) (κ.prod volume)) :
    Integrable (fun z => (priceWeight z.2)^2*q z) (κ.prod volume) ∧
    (∫ z, (priceWeight z.2)^2*q z ∂κ.prod volume) ≤
      2*((∫ z, q z ∂κ.prod volume)+(∫ z, z.2^4*q z ∂κ.prod volume)) := by
  have hsum : Integrable (fun z => q z+z.2^4*q z) (κ.prod volume) := hq.add hx
  have hmeas : AEStronglyMeasurable (fun z => (priceWeight z.2)^2*q z) (κ.prod volume) :=
    ((priceWeight_measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable.mul hq.aestronglyMeasurable
  have hpoint : ∀ᵐ z ∂κ.prod volume, (priceWeight z.2)^2*q z ≤ 2*(q z+z.2^4*q z) := by
    filter_upwards [hpp] with z hz
    have hh := mul_le_mul_of_nonneg_right (priceWeight_sq_le_fourth z.2) hz
    nlinarith
  have hi : Integrable (fun z => (priceWeight z.2)^2*q z) (κ.prod volume) := by
    apply (hsum.const_mul 2).mono' hmeas
    filter_upwards [hpoint,hpp] with z hz hpz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hpz)] using hz
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hsum.const_mul 2) hpoint
  rw [integral_const_mul,integral_add hq hx] at hh
  exact hh

end
end LSV
