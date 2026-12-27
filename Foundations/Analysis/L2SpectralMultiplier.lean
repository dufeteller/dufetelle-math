/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Weighted modal energies give genuine square-integrable Hilbert curves. -/

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

/-- A square-integrable weighted spectral energy constructs an L² Hilbert
curve with the prescribed multiplied coefficients almost everywhere. -/
theorem exists_memLp_spectralMultiplier {S ι H : Type*} [MeasurableSpace S]
    [Countable ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure S) (b : HilbertBasis ι ℂ H) (U : S → H)
    (σ : ι → ℂ) (A : ι → ℝ) (hσ : ∀ i, ‖σ i‖ ^ 2 ≤ A i)
    (hU : AEStronglyMeasurable U μ)
    (hB : (∫⁻ s, ∑' i, ENNReal.ofReal (A i * ‖⟪b i,U s⟫_ℂ‖ ^ 2) ∂μ) < ∞) :
    ∃ V : S → H, MemLp V 2 μ ∧ (∀ᵐ s ∂μ, ∀ i, ⟪b i,V s⟫_ℂ = σ i * ⟪b i,U s⟫_ℂ) ∧
      (∫⁻ s, ENNReal.ofReal (‖V s‖ ^ 2) ∂μ) ≤
        ∫⁻ s, ∑' i, ENNReal.ofReal (A i * ‖⟪b i,U s⟫_ℂ‖ ^ 2) ∂μ := by
  classical
  let c (i : ι) (s : S) := σ i * ⟪b i,U s⟫_ℂ
  let W (s : S) := ∑' i, ENNReal.ofReal (‖c i s‖ ^ 2)
  let D (s : S) := ∑' i, ENNReal.ofReal (A i * ‖⟪b i,U s⟫_ℂ‖ ^ 2)
  have cm (i : ι) : AEStronglyMeasurable (c i) μ :=
    ((innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable hU).const_mul _
  have wM : AEMeasurable W μ := AEMeasurable.tsum
    (fun i => ((cm i).norm.pow 2).aemeasurable.ennreal_ofReal)
  have dw (s : S) : W s ≤ D s := by
    apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.ofReal_le_ofReal
    dsimp only [c]
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hσ i) (sq_nonneg _)
  have iW : (∫⁻ s, W s ∂μ) < ∞ := (lintegral_mono dw).trans_lt hB
  have hw : ∀ᵐ s ∂μ, W s ≠ ∞ := (ae_lt_top' wM iW.ne).mono (fun s hs => hs.ne)
  have hsummable {s : S} (hs : W s ≠ ∞) : Summable (fun i => ‖c i s‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hs
  have hmem {s : S} (hs : W s ≠ ∞) : Memℓp (fun i => c i s) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsummable hs
  let V (s : S) := if hs : W s ≠ ∞ then b.repr.symm ⟨_,hmem hs⟩ else 0
  have he (s : S) (hs : W s ≠ ∞) (i : ι) : ⟪b i,V s⟫_ℂ = c i s := by
    rw [← b.repr_apply_apply]
    change b.repr (if h : W s ≠ ∞ then b.repr.symm ⟨_,hmem h⟩ else 0) i = _
    rw [dite_eq_left hs, b.repr.apply_symm_apply]
  have mv (i : ι) : AEStronglyMeasurable (fun s => b.repr (V s) i) μ := by
    apply (cm i).congr
    filter_upwards [hw] with s hs
    rw [b.repr_apply_apply, he s hs i]
  have mv' : AEStronglyMeasurable V μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun I s => ∑ i ∈ I, b.repr (V s) i • b i)
    · intro I
      exact I.aestronglyMeasurable_fun_sum (fun i _ =>
        (mv i).smul (aestronglyMeasurable_const (b := b i)))
    · exact ae_of_all _ (fun s => b.hasSum_repr (V s))
  have ew : (fun s => ENNReal.ofReal (‖V s‖ ^ 2)) =ᵐ[μ] W := by
    filter_upwards [hw] with s hs
    have hp := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (b.repr (V s))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map, b.repr_apply_apply, he s hs] at hp
    rw [hp]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hsummable hs)
  refine ⟨V, (memLp_two_iff_integrable_sq_norm mv').mpr ?_, hw.mono (fun s hs => he s hs), ?_⟩
  · refine ⟨mv'.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _)), lintegral_congr_ae ew]
    exact iW
  · rw [lintegral_congr_ae ew]
    exact lintegral_mono dw

end DufetelleMath.Analysis
