import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditioned multipliers and normalized ratios

The integrability of the scaled variable suffices for scaling an
identified conditional moment. Positivity of the multiplier and moment
then gives a positive denominator and cancellation almost everywhere.
-/

open MeasureTheory Filter

set_option autoImplicit false

namespace LSV

/-- Pull out an almost everywhere measurable conditioned multiplier,
with integrability of the product supplied directly. -/
theorem conditional_moment_mul_of_integrable {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (V M H : Ω → ℝ) (hi : Integrable V μ)
    (hM : M =ᵐ[μ] μ[V | m]) (hH : AEStronglyMeasurable[m] H μ)
    (hprod : Integrable (fun ω => H ω * V ω) μ) :
    Integrable (fun ω => H ω * M ω) μ ∧
      (fun ω => H ω * M ω) =ᵐ[μ] μ[fun ω => H ω * V ω | m] := by
  have hp := condExp_mul_of_aestronglyMeasurable_left hH hprod hi
  have he : (fun ω => H ω * M ω) =ᵐ[μ] μ[fun ω => H ω * V ω | m] := by
    filter_upwards [hM, hp] with ω hω hpω
    exact (congrArg (H ω * ·) hω).trans hpω.symm
  exact ⟨integrable_condExp.congr he.symm, he⟩

/-- Positive conditioned multipliers leave the normalized quotient
unchanged almost everywhere, even when the multiplier is unbounded. -/
theorem conditional_variance_multiplier_of_integrable {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (V M H : Ω → ℝ) (hi : Integrable V μ)
    (hM : M =ᵐ[μ] μ[V | m]) (hH : AEStronglyMeasurable[m] H μ)
    (hprod : Integrable (fun ω => H ω * V ω) μ)
    (hHp : ∀ᵐ ω ∂μ, 0 < H ω) (hMp : ∀ᵐ ω ∂μ, 0 < M ω) :
    Integrable (fun ω => H ω * M ω) μ ∧
      (fun ω => H ω * M ω) =ᵐ[μ] μ[fun ω => H ω * V ω | m] ∧
      ∀ᵐ ω ∂μ, 0 < H ω * M ω ∧ H ω * V ω / (H ω * M ω) = V ω / M ω := by
  obtain ⟨hI, he⟩ := conditional_moment_mul_of_integrable m μ V M H hi hM hH hprod
  refine ⟨hI, he, ?_⟩
  filter_upwards [hHp, hMp] with ω hp hq
  exact ⟨mul_pos hp hq, mul_div_mul_left (V ω) (M ω) hp.ne'⟩

end LSV
