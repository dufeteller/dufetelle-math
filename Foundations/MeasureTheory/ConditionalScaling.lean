/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Deterministic scaling of conditional moments

A positive deterministic scale multiplies a conditional moment by the same
factor. In a normalized quotient, the two scale factors cancel. The
time-indexed result applies this argument at almost every time, with no
uniform bound on the scale.
-/

open MeasureTheory Filter

namespace LSV.Calibration

/-- A real constant rescales an integrable variable and its conditional moment. -/
theorem conditional_moment_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (v M : Ω → ℝ)
    (c : ℝ) (hv : Integrable v μ) (hM : Integrable M μ)
    (hcond : M =ᵐ[μ] μ[v | 𝒢]) :
    Integrable (fun ω => c * v ω) μ ∧
    Integrable (fun ω => c * M ω) μ ∧
    (fun ω => c * M ω) =ᵐ[μ] μ[fun ω => c * v ω | 𝒢] := by
  refine ⟨hv.const_mul c, hM.const_mul c, ?_⟩
  change c • M =ᵐ[μ] μ[c • v | 𝒢]
  exact (hcond.const_smul c).trans (condExp_smul (μ := μ) c v 𝒢).symm

/-- An almost-everywhere time statement about conditional moments is
preserved by positive deterministic time scaling. The normalized
quotient is unchanged pointwise for every time and sample. -/
theorem conditional_moment_time_scale {ι Ω : Type*}
    [MeasurableSpace ι] [MeasurableSpace Ω] (ν : Measure ι) (μ : Measure Ω)
    (𝒢 : ι → MeasurableSpace Ω) (v M : ι → Ω → ℝ)
    (c : ι → ℝ) (hc : ∀ t, 0 < c t)
    (hcond : ∀ᵐ t ∂ν, Integrable (v t) μ ∧ Integrable (M t) μ ∧
      M t =ᵐ[μ] μ[v t | 𝒢 t]) :
    (∀ᵐ t ∂ν, Integrable (fun ω => c t * v t ω) μ ∧
      Integrable (fun ω => c t * M t ω) μ ∧
      (fun ω => c t * M t ω) =ᵐ[μ] μ[fun ω => c t * v t ω | 𝒢 t]) ∧
    ∀ t ω, (c t * v t ω) / (c t * M t ω) = v t ω / M t ω := by
  refine ⟨hcond.mono fun t ht => ?_, fun t ω => mul_div_mul_left _ _ (hc t).ne'⟩
  exact conditional_moment_const_mul μ (𝒢 t) (v t) (M t) (c t)
    ht.1 ht.2.1 ht.2.2

end LSV.Calibration
