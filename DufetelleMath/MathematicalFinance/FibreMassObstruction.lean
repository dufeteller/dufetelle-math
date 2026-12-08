import Foundations.Analysis.ConcentratedRayObstruction
import DufetelleMath.MathematicalFinance.RelativeCalibrationFlux
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-! The fixed-marginal unit-square counterexample in V13, Proposition 2.2. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DufetelleMath.MathematicalFinance.RelativeFlux.MassObstruction

noncomputable section

/-- Lebesgue probability on one coordinate of the unit square. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitMeasure where
  measure_univ := by norm_num [unitMeasure, Measure.restrict_apply, Real.volume_Icc]

/-- The state and factor coordinates both use the same Lebesgue probability. -/
noncomputable def squareMeasure : Measure (ℝ × ℝ) := unitMeasure.prod unitMeasure

instance : IsProbabilityMeasure squareMeasure := inferInstanceAs (IsProbabilityMeasure (unitMeasure.prod unitMeasure))

private def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def band (n : ℕ) : Set ℝ := Ioc 0 (radius n)

private instance bandDecidable (n : ℕ) (x : ℝ) : Decidable (x ∈ band n) :=
  inferInstanceAs (Decidable ((0 : ℝ) < x ∧ x ≤ radius n))

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
private theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  unfold radius
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem band_real (n : ℕ) : unitMeasure.real (band n) = radius n := by
  have hsub : band n ⊆ Icc (0 : ℝ) 1 := fun _ h => ⟨h.1.le, h.2.trans (radius_le_one n)⟩
  have hm : MeasurableSet (band n) := measurableSet_Ioc
  rw [Measure.real_def, unitMeasure, Measure.restrict_apply hm, inter_eq_left.mpr hsub,
    band, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (radius_pos n).le]

private def side (y : ℝ) : ℝ := if y < 1 / 2 then 1 else -1
private noncomputable def spike (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ band n then side p.2 else 0

private theorem spike_abs_le (n : ℕ) (p : ℝ × ℝ) : |spike n p| ≤ 1 := by
  unfold spike side
  split
  · split <;> norm_num
  · norm_num

private theorem measurable_spike (n : ℕ) : Measurable (spike n) := by
  have hside : Measurable (fun p : ℝ × ℝ => side p.2) :=
    measurable_const.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
  exact hside.ite (measurable_fst (measurableSet_Ioc : MeasurableSet (band n))) measurable_const

private theorem integrable_spike (n : ℕ) : Integrable (spike n) squareMeasure :=
  Integrable.of_bound (measurable_spike n).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun p => by simp only [Real.norm_eq_abs]; exact spike_abs_le n p

/-- A unit-amplitude signed spike, interpreted as an actual (L^1) class. -/
noncomputable def spikeL1 (n : ℕ) : (ℝ × ℝ) →₁[squareMeasure] ℝ :=
  (integrable_spike n).toL1 (spike n)

private theorem abs_spike_eq (n : ℕ) (p : ℝ × ℝ) : |spike n p| =
    ((band n) ×ˢ (univ : Set ℝ)).indicator (fun _ => 1) p := by
  have hm : p ∈ band n ×ˢ (univ : Set ℝ) ↔ p.1 ∈ band n := by simp
  by_cases hp : p.1 ∈ band n
  · rw [indicator_of_mem (hm.mpr hp)]
    unfold spike side
    simp only [hp, ite_true]
    split <;> norm_num
  · simp only [spike, hp, ite_false, abs_zero, indicator_of_notMem (mt hm.mp hp)]

private theorem norm_spikeL1 (n : ℕ) : ‖spikeL1 n‖ = radius n := by
  rw [spikeL1, Integrable.norm_toL1_eq_lintegral_norm]
  simp_rw [Real.norm_eq_abs, abs_spike_eq]
  let S := band n ×ˢ (univ : Set ℝ)
  have he (z : ℝ × ℝ) : ENNReal.ofReal (S.indicator (fun _ => 1) z) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) z := by
    by_cases hz : z ∈ S <;> simp [hz]
  change (∫⁻ z, ENNReal.ofReal (S.indicator (fun _ => 1) z) ∂squareMeasure).toReal = _
  simp_rw [he]
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  change (∫⁻ z, S.indicator 1 z ∂squareMeasure).toReal = _
  rw [lintegral_indicator_one hS]
  change (unitMeasure.prod unitMeasure).real (band n ×ˢ univ) = _
  rw [Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def, band_real]

/-- The reference density is the uniform law on the unit square. -/
noncomputable def baseDensity : (ℝ × ℝ) →₁[squareMeasure] ℝ :=
  (integrable_const 1).toL1 (fun _ => 1)

/-- The density of the particular admissible perturbation under consideration. -/
noncomputable def density (n : ℕ) (t : ℝ) (p : ℝ × ℝ) : ℝ := 1 + (t / 2) * spike n p

private theorem integrable_density (n : ℕ) (t : ℝ) : Integrable (density n t) squareMeasure :=
  (integrable_const 1).add ((integrable_spike n).const_mul _)

private theorem densityL1_eq (n : ℕ) (t : ℝ) :
    (integrable_density n t).toL1 (density n t) = baseDensity + t • ((1 / 2 : ℝ) • spikeL1 n) := by
  change (Integrable.add (integrable_const 1) ((integrable_spike n).const_mul (t / 2))).toL1
      ((fun _ => 1) + (t / 2) • spike n) = _
  rw [Integrable.toL1_add _ _ (integrable_const 1) ((integrable_spike n).smul (t / 2)),
    Integrable.toL1_smul' (spike n) (integrable_spike n), smul_smul]
  simp [baseDensity, spikeL1, div_eq_mul_inv]

private theorem positive_density {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (n : ℕ) (p : ℝ × ℝ) :
    density n t p ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  have hprod : |t / 2 * spike n p| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num)) (spike_abs_le n p)).trans
      (div_le_div_of_nonneg_right (abs_le.mpr ht) (by norm_num))
  have h := abs_le.mp hprod
  exact ⟨by dsimp [density]; linarith [h.1], by dsimp [density]; linarith [h.2]⟩

private theorem lower_half_real : unitMeasure.real (Iio (1 / 2 : ℝ)) = 1 / 2 := by
  have he : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨hl, h0, _⟩
      exact ⟨h0, hl⟩
    · rintro ⟨h0, hl⟩
      exact ⟨hl, h0, by linarith⟩
  rw [Measure.real_def, unitMeasure, Measure.restrict_apply measurableSet_Iio, he, Real.volume_Ico]
  norm_num

private theorem integral_halves (a b : ℝ) :
    ∫ y : ℝ, (if y < 1 / 2 then a else b) ∂unitMeasure = (a + b) / 2 := by
  change (∫ y : ℝ, (Iio (1 / 2 : ℝ)).piecewise (fun _ => a) (fun _ => b) y ∂unitMeasure) = _
  rw [integral_piecewise measurableSet_Iio (integrable_const a).integrableOn (integrable_const b).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    measureReal_compl measurableSet_Iio, probReal_univ, lower_half_real]
  ring

private def variance (y : ℝ) : ℝ := if y < 1 / 2 then 1 else 2

/-- The price marginal is exactly one for every member of every admissible ray. -/
theorem density_marginal (n : ℕ) (t x : ℝ) :
    ∫ y, density n t (x, y) ∂unitMeasure = 1 := by
  by_cases h : x ∈ band n
  · have he (y : ℝ) : density n t (x, y) = if y < 1 / 2 then 1 + t / 2 else 1 - t / 2 := by
      by_cases hy : y < 1 / 2 <;> simp only [density, spike, side, h, hy, ite_true, ite_false, mul_one, mul_neg, ← sub_eq_add_neg]
    simp_rw [he]
    rw [integral_halves]
    ring
  · simp [density, spike, h, integral_const, probReal_univ]

private theorem weighted_moment (n : ℕ) (t x : ℝ) :
    ∫ y, variance y * density n t (x, y) ∂unitMeasure = 3 / 2 - if x ∈ band n then t / 4 else 0 := by
  by_cases h : x ∈ band n
  · have he (y : ℝ) : variance y * density n t (x, y) =
        if y < 1 / 2 then 1 + t / 2 else 2 * (1 - t / 2) := by
      by_cases hy : y < 1 / 2 <;> simp only [variance, density, spike, side, h, hy, ite_true, ite_false, mul_one, one_mul, mul_neg, ← sub_eq_add_neg]
    simp_rw [he]
    rw [integral_halves]
    simp only [h, ite_true]
    ring
  · have he (y : ℝ) : variance y * density n t (x, y) = if y < 1 / 2 then 1 else 2 := by
      by_cases hy : y < 1 / 2 <;> simp only [variance, density, spike, h, hy, ite_true, ite_false, mul_zero, add_zero, mul_one]
    simp_rw [he]
    rw [integral_halves]
    norm_num [h]

/-- Interpret the recalibrated flux fibre by fibre with the actual variance profile. -/
def squareFlux (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  flux unitMeasure (fun y => p (z.1, y)) (fun y => variance y * p (z.1, y)) z.2

private def profile (t : ℝ) : ℝ := 8 * t / (3 * (6 - t))

private theorem referenceFlux (z : ℝ × ℝ) : squareFlux (fun _ => 1) z = (2 / 3) * variance z.2 := by
  have he : (∫ y, variance y ∂unitMeasure) = 3 / 2 := by
    change (∫ y : ℝ, (if y < 1 / 2 then 1 else 2) ∂unitMeasure) = _
    rw [integral_halves]
    norm_num
  norm_num [squareFlux, flux, he, integral_const, probReal_univ]

private theorem flux_profile {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (n : ℕ) (z : ℝ × ℝ) :
    squareFlux (density n t) z = squareFlux (fun _ => 1) z + profile t * spike n z := by
  rw [referenceFlux]
  have he : 6 - t ≠ 0 := by linarith [ht.2]
  have he' : (3 / 2 : ℝ) - t / 4 = (6 - t) / 4 := by ring
  unfold squareFlux flux
  rw [density_marginal, weighted_moment]
  by_cases hx : z.1 ∈ band n
  · by_cases hy : z.2 < 1 / 2 <;>
      simp only [hx, variance, density, spike, side, hy, ite_true, ite_false, profile] <;>
      rw [he'] <;> field_simp [he] <;> ring
  · simp [density, spike, hx, div_div_eq_mul_div]

/-- The admissible fixed-marginal densities in the unit-square example. -/
def AdmissibleDensity : Set ((ℝ × ℝ) →₁[squareMeasure] ℝ) :=
  {f | ∃ (p : ℝ × ℝ → ℝ) (hp : Integrable p squareMeasure), f = hp.toL1 p ∧
    (∀ᵐ z ∂squareMeasure, p z ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
    (∀ᵐ x ∂unitMeasure, (∫ y, p (x, y) ∂unitMeasure) = 1)}

private theorem density_admissible (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (integrable_density n t).toL1 (density n t) ∈ AdmissibleDensity :=
  ⟨density n t, integrable_density n t, rfl,
    Eventually.of_forall (positive_density ht n), Eventually.of_forall (density_marginal n t)⟩

private theorem integrable_referenceFlux : Integrable (squareFlux (fun _ => 1)) squareMeasure := by
  have hm : Measurable (fun z : ℝ × ℝ => variance z.2) :=
    measurable_const.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
  have hi : Integrable (fun z : ℝ × ℝ => (2 / 3 : ℝ) * variance z.2) squareMeasure :=
    (Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun z => by
      by_cases hz : z.2 < 1 / 2 <;> norm_num [variance, hz])).const_mul _
  exact hi.congr (Eventually.of_forall fun z => (referenceFlux z).symm)

private theorem hasDerivAt_profile : HasDerivAt profile (4 / 9) 0 := by
  have hnum : HasDerivAt (fun t : ℝ => 8 * t) 8 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 8
  have hden : HasDerivAt (fun t : ℝ => 3 * (6 - t)) (-3) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 6).const_mul 3
  convert hnum.div hden (by norm_num) using 1
  · rfl
  · norm_num [Pi.div_apply]

/-- The order-one remainder at a complete spike has the constant relative
mass `8/45`, independently of the width of the band. -/
theorem fullStep_remainder_ratio (n : ℕ) :
    ‖(profile 1 - 4 / 9) • spikeL1 n‖ / ‖(1 / 2 : ℝ) • spikeL1 n‖ = 8 / 45 := by
  have h : |profile 1 - 4 / 9| = 4 / 45 := by norm_num [profile]
  simp only [norm_smul, norm_spikeL1, Real.norm_eq_abs, h, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  field_simp [(radius_pos n).ne']
  norm_num

/-- The calibrated flux on the unit square has no Fréchet derivative in the
mass norm at the uniform density, relative even to the fixed-marginal densities
bounded between `1/2` and `3/2`. Every extension agreeing with the actual
admissible fluxes has the same obstruction. -/
theorem not_differentiable_fixed_marginal
    (G : ((ℝ × ℝ) →₁[squareMeasure] ℝ) → ((ℝ × ℝ) →₁[squareMeasure] ℝ))
    (hagrees : ∀ (p : ℝ × ℝ → ℝ) (hp : Integrable p squareMeasure), hp.toL1 p ∈ AdmissibleDensity →
      ∀ hF : Integrable (squareFlux p) squareMeasure, G (hp.toL1 p) = hF.toL1 (squareFlux p)) :
    ¬ ∃ d : ((ℝ × ℝ) →₁[squareMeasure] ℝ) →L[ℝ] ((ℝ × ℝ) →₁[squareMeasure] ℝ),
      HasFDerivWithinAt G d AdmissibleDensity baseDensity := by
  have hb : baseDensity ∈ AdmissibleDensity := by
    have h := density_admissible 0 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    rwa [densityL1_eq, zero_smul, add_zero] at h
  have hFbase : G baseDensity = integrable_referenceFlux.toL1 (squareFlux (fun _ => 1)) :=
    hagrees (fun _ => 1) (integrable_const 1) hb integrable_referenceFlux
  apply Analysis.not_hasFDerivWithinAt_of_rayProfiles G baseDensity AdmissibleDensity
    (fun n => (1 / 2 : ℝ) • spikeL1 n) spikeL1 profile (4 / 9) (1 / 2)
  · norm_num
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_smul, Real.norm_eq_abs, norm_spikeL1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa only [mul_zero, radius] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  · intro n
    rw [norm_smul, Real.norm_eq_abs, norm_spikeL1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ⟨mul_pos (by norm_num) (radius_pos n), le_rfl⟩
  · intro n t ht
    rw [← densityL1_eq]
    exact density_admissible n ht
  · intro n t ht
    let f := squareFlux (fun _ => 1)
    have hFsum : Integrable (f + profile t • spike n) squareMeasure :=
      integrable_referenceFlux.add ((integrable_spike n).const_mul _)
    have he : squareFlux (density n t) =ᵐ[squareMeasure] (f + profile t • spike n) :=
      Eventually.of_forall (flux_profile ht n)
    have hF := hFsum.congr he.symm
    rw [← densityL1_eq, hagrees (density n t) (integrable_density n t) (density_admissible n ht) hF, hFbase]
    have hclass : hF.toL1 (squareFlux (density n t)) = hFsum.toL1 (f + profile t • spike n) :=
      (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr he
    rw [hclass, Integrable.toL1_add _ _ integrable_referenceFlux ((integrable_spike n).smul (profile t)),
      Integrable.toL1_smul' (spike n) (integrable_spike n)]
    rfl
  · exact hasDerivAt_profile
  · norm_num [profile]

end

end DufetelleMath.MathematicalFinance.RelativeFlux.MassObstruction
