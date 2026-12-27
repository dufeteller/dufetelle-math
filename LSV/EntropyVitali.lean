/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeakEntropyLimit
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Foundations.MeasureTheory.EntropyVitali

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace LSV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- On a finite measure space, a uniformly bounded nonnegative moment of a
nonnegative sequence controls the uniform integrability of a continuous transform.
The absolute value of the transform must be bounded by every positive multiple of
the moment function up to an additive constant on the nonnegative half-line. -/
theorem growth_uniformIntegrable
    (f : ℕ → Ω → ℝ) (W Φ : ℝ → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => W (f n x)) μ)
    (hWpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ W (f n x))
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, W (f n x) ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hΦ : Continuous Φ)
    (hgrowth : ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |Φ x| ≤ ε*W x+K) :
    UniformIntegrable (fun n x => Φ (f n x)) 1 μ :=
  growth_uniformIntegrable_of_moment_bound f W Φ C hf hsq hWpos hC hbound hpos hΦ hgrowth

theorem subquadratic_uniformIntegrable
    (f : ℕ → Ω → ℝ) (Φ : ℝ → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => (f n x)^2) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (f n x)^2 ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hΦ : Continuous Φ)
    (hgrowth : ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |Φ x| ≤ ε*x^2+K) :
    UniformIntegrable (fun n x => Φ (f n x)) 1 μ :=
  growth_uniformIntegrable f (fun x => x^2) Φ C hf hsq
    (fun _ => Eventually.of_forall (fun _ => sq_nonneg _)) hC hbound hpos hΦ hgrowth

/-- For nonnegative functions on a finite measure space, a uniform integrable
power bound of order greater than one and almost-everywhere convergence imply
that the limiting entropy density is integrable and the entropy densities converge in L¹. -/
theorem entropy_vitali_Lp (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (m C : ℝ) (hm : 1 < m)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => (f n x)^m) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (f n x)^m ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable (fun x => g x*Real.log (g x)) μ ∧
    Tendsto (fun n => ∫ x, |f n x*Real.log (f n x)-g x*Real.log (g x)| ∂μ) atTop (𝓝 0) :=
  entropy_vitali_of_integrable_power f g m C hm hf hsq hC hbound hpos hconv

theorem entropy_vitali_L1 (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => (f n x)^2) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (f n x)^2 ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable (fun x => g x*Real.log (g x)) μ ∧
    Tendsto (fun n => ∫ x, |f n x*Real.log (f n x)-g x*Real.log (g x)| ∂μ) atTop (𝓝 0) := by
  apply entropy_vitali_Lp f g 2 C (by norm_num) hf
  · simpa only [Real.rpow_two] using hsq
  · exact hC
  · simpa only [Real.rpow_two] using hbound
  · exact hpos
  · exact hconv

end
end LSV
