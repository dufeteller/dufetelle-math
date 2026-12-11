import LSV.DriftCorrectedProductAlgebra
import LSV.LocalizedEnergyPrimitive
import DufetelleMath.Probability.RegularProcessVersion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

-- Materialize the congruence theorem provided by the historical interface.
run_cmd do
  Lean.Elab.Command.liftCoreM <| Lean.executeReservedNameAction
    `LSV.OriginalLSVCoefficientValues.progressivePrimitive.congr_simp

/-- Repair only a single null set of paths of the actual L1 time primitive.
Signed densities are allowed; nonnegative densities additionally give an
everywhere increasing version. No moment of an inverse density is used. -/
theorem exists_regular_progressive_primitive
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T) [Fact ((0 : ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0 : ℝ) d.T → Ω → ℝ) (hU : IsStronglyProgressive ℱ U)
    (hi : ∀ᵐ u ∂μ, IntegrableOn (fun s => d.progressiveRealExtension hT U s u) (Ioc 0 d.T)) :
    ∃ A : Icc (0 : ℝ) d.T → Ω → ℝ,
      StronglyAdapted (relativeCompletedFiltration μ ℱ) A ∧
      (∀ u, Continuous (A · u)) ∧ (∀ u, A ⊥ u = 0) ∧
      ((∀ t u, 0 ≤ U t u) → ∀ u, Monotone (A · u)) ∧
      (∀ᵐ u ∂μ, ∀ t, A t u = d.progressivePrimitive hT U t u) := by
  exact DufetelleMath.Probability.exists_regular_progressive_primitive hT μ ℱ U hU hi

end OriginalLSVCoefficientValues
end
end LSV
