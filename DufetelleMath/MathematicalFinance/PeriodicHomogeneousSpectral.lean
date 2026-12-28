/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherFourierModes
import Foundations.Analysis.ForcedFourierSpectralEstimates

/-! Explicit sums of actual coefficients of the periodic homogeneous inverse. -/

open MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- The order shift weight for Fourier series on the unit torus. -/
def periodicUnitFourierWeight (i : Fin 2 → ℤ) : ℝ :=
  1 + ‖rectangleDerivativeMultiplier 1 (i 0)‖ ^ 2 + ‖rectangleDerivativeMultiplier 1 (i 1)‖ ^ 2

private theorem homogeneous_modes_common_budget (i : Fin 2 → ℤ) (f : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (hf₂ : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 T) :
    let ω := 2 * Real.pi
    let r := periodicDiffusionFourierRate 1 1 (1 / 2) (1 / 2) i
    let w := periodicUnitFourierWeight i
    let U := Analysis.forcedFourierMode r f
    let F := ∫ t in 0..T, ‖f t‖ ^ 2
    let C := max T (2 + 2 / ω ^ 2)
    w ^ 2 * (∫ t in 0..T, ‖U t‖ ^ 2) ≤ C ^ 2 * F ∧
      (∀ t ∈ Icc 0 T, w * ‖U t‖ ^ 2 ≤ C * F) ∧
      (∫ t in 0..T, ‖r * U t + f t‖ ^ 2) ≤ (1 + ω⁻¹ ^ 2) * F := by
  intro ω r w U F C
  by_cases hi : i = 0
  · refine Analysis.forcedFourierMode_uniform_estimates r f hT (by dsimp only [w, periodicUnitFourierWeight]; positivity)
      (Or.inl ⟨?_,?_⟩) hf hf₂
    · simp [r, hi, periodicDiffusionFourierRate, rectangleDerivativeMultiplier]
    · simp [w, hi, periodicUnitFourierWeight, rectangleDerivativeMultiplier]
  · let B := 2 + 2 / ω ^ 2
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hBC : B ≤ C := le_max_right _ _
    have hF : 0 ≤ F := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
    have hfull := homogeneousTangentMode_weighted_estimates i hi f hT hf hf₂
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div] at hfull
    refine ⟨?_,?_,hfull.2.2⟩
    · exact hfull.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBC 2) hF)
    · intro t ht
      have sub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]
        exact Icc_subset_Icc_right ht.2
      have hslice := homogeneousTangentMode_weighted_estimates i hi f ht.1
        (hf.mono_set sub) (hf₂.mono_set sub)
      have hmono : (∫ s in 0..t, ‖f s‖ ^ 2) ≤ F :=
        integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => sq_nonneg _) hf₂
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div] at hslice
      exact hslice.2.1.trans ((mul_le_mul_of_nonneg_left hmono hB).trans
        (mul_le_mul_of_nonneg_right hBC hF))

private theorem sum_spectral_budget {ι : Type*} (ρ : ι → ℝ≥0∞) (F G : ι → ℝ) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ i, G i ≤ k * F i) :
    (∑' i, ρ i * ENNReal.ofReal (G i)) ≤ ENNReal.ofReal k * ∑' i, ρ i * ENNReal.ofReal (F i) := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => by
    rw [mul_left_comm (ENNReal.ofReal k), ← ENNReal.ofReal_mul hk]
    gcongr
    exact h i)

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The explicit homogeneous inverse bounds apply to the value and
derivative of the actual parabolic graph and to the continuous trace.
The common weights may in particular be chosen as the order-`s` Sobolev weights. -/
theorem periodicHigherHomogeneousDiffusion_spectral_bound {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (g : periodicHigherEnergyGraph 1 1 T s) (ρ : (Fin 2 → ℤ) → ℝ≥0∞) :
    let F := periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2) g
    let ω := 2 * Real.pi
    let C := max T (2 + 2 / ω ^ 2)
    let w := periodicUnitFourierWeight
    let coeff (k : ℕ) := periodicHigherFourierCoefficient zero_lt_one zero_lt_one k
    let total := ∑' i, ρ i * ENNReal.ofReal (∫ t in 0..T, ‖coeff s i (F t)‖ ^ 2)
    (∑' i, ρ i * ENNReal.ofReal
      (w i ^ 2 * ∫ t in 0..T, ‖coeff (s + 2) i (g.val.1 t)‖ ^ 2)) ≤ ENNReal.ofReal (C ^ 2) * total ∧
      (∀ t : ↥(Icc 0 T), (∑' i, ρ i * ENNReal.ofReal
        (w i * ‖coeff (s + 1) i (periodicHigherContinuousTrace hT s g t)‖ ^ 2)) ≤ ENNReal.ofReal C * total) ∧
      (∑' i, ρ i * ENNReal.ofReal (∫ t in 0..T, ‖coeff s i (g.val.2 t)‖ ^ 2)) ≤
        ENNReal.ofReal (1 + ω⁻¹ ^ 2) * total := by
  intro F ω C w coeff total
  let r := periodicDiffusionFourierRate 1 1 (1 / 2) (1 / 2)
  let f (i : Fin 2 → ℤ) (t : ℝ) := coeff s i (F t)
  let U (i : Fin 2 → ℤ) := Analysis.forcedFourierMode (r i) (f i)
  have iF (i : Fin 2 → ℤ) : MemLp (f i) 2 (volume.restrict (Ioc 0 T)) :=
    (coeff s i).comp_memLp' (Lp.memLp F)
  have bounds (i : Fin 2 → ℤ) := homogeneous_modes_common_budget i (f i) hT
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((iF i).integrable (by norm_num)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((iF i).integrable_norm_pow (by norm_num)))
  have value_eq (i : Fin 2 → ℤ) :
      (∫ t in 0..T, ‖coeff (s + 2) i (g.val.1 t)‖ ^ 2) = ∫ t in 0..T, ‖U i t‖ ^ 2 := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT]
    exact (periodicHigherDiffusionOperator_fourier_modes zero_lt_one zero_lt_one hT s _ _ g i).1.mono
      (fun t ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
  have deriv_eq (i : Fin 2 → ℤ) :
      (∫ t in 0..T, ‖coeff s i (g.val.2 t)‖ ^ 2) = ∫ t in 0..T, ‖r i * U i t + f i t‖ ^ 2 := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT]
    exact (periodicHigherDiffusionOperator_fourier_modes zero_lt_one zero_lt_one hT s _ _ g i).2.mono
      (fun t ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
  refine ⟨sum_spectral_budget ρ _ _ (sq_nonneg C) (fun i => ?_), fun t => ?_,
    sum_spectral_budget ρ _ _ (by positivity) (fun i => ?_)⟩
  · rw [value_eq]
    exact (bounds i).1
  · refine sum_spectral_budget ρ _ _ (hT.trans (le_max_left _ _)) (fun i => ?_)
    have h := periodicHigherDiffusionOperator_fourier_trace hT s (1 / 2) (1 / 2) g i t
    rw [show coeff (s + 1) i (periodicHigherContinuousTrace hT s g t) = U i t.val from h]
    exact (bounds i).2.1 t.val t.prop
  · rw [deriv_eq]
    exact (bounds i).2.2

end
end DufetelleMath.MathematicalFinance
