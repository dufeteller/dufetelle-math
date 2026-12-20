import Foundations.Analysis.TwoFixingFourierPriceIdentification
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Metrizable.Basic

/-! Uniqueness of the wrapped two-fixing law from the joint characteristic values. -/

open AddCircle Filter MeasureTheory
open scoped BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.Analysis

/-- The countable set of product Fourier-character expectations determines
the entire finite law on the two fixing circles. -/
theorem measure_eq_of_twoFixing_characteristic {T S : ℝ} [Fact (0 < T)] [Fact (0 < S)]
    (μ ν : Measure (AddCircle T × AddCircle S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hChar : ∀ n : ℤ × ℤ, (∫ x, addCircleTensorFourier n x ∂μ) = ∫ x, addCircleTensorFourier n x ∂ν) :
    μ = ν := by
  let P := AddCircle T × AddCircle S
  let : TopologicalSpace.PseudoMetrizableSpace (AddCircle T) :=
    (homeomorphCircle (Fact.out : 0 < T).ne').isInducing.pseudoMetrizableSpace
  let : TopologicalSpace.PseudoMetrizableSpace (AddCircle S) :=
    (homeomorphCircle (Fact.out : 0 < S).ne').isInducing.pseudoMetrizableSpace
  let μ' : FiniteMeasure P := ⟨μ,inferInstance⟩
  let ν' : FiniteMeasure P := ⟨ν,inferInstance⟩
  have h : μ' = ν' := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let F (u : P) := (f u : ℂ)
    have hF : Continuous F := Complex.continuous_ofReal.comp f.continuous
    have hb (u : P) : ‖F u‖ ≤ ‖f‖ := (Complex.norm_real (f u)).trans_le (f.norm_coe_le_norm u)
    have hInt : (∫ u, F u ∂μ) = ∫ u, F u ∂ν :=
      integral_eq_of_twoFixing_characteristic μ ν hChar hF.measurable hb
        (ae_of_all _ fun _ => hF.continuousAt) (ae_of_all _ fun _ => hF.continuousAt)
    change (∫ u, f u ∂μ) = ∫ u, f u ∂ν
    exact Complex.ofReal_injective (by simpa only [F,integral_complex_ofReal] using hInt)
  exact congrArg (fun m : FiniteMeasure P => (m : Measure P)) h

end DufetelleMath.Analysis
