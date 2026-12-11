import LSV.LocalizedEnergyStoppingTimes
import DufetelleMath.Probability.RegularProcessVersion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual energy primitive of a progressive field. This definition
requires no integrability in expectation. -/
def progressiveEnergy (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (t : Icc (0:ℝ) d.T) (ω : Ω) : ℝ :=
  ∫s in Ioc 0 t.1,(d.progressiveRealExtension hT U s ω)^2

theorem progressiveEnergy_adapted
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U) :
    StronglyAdapted ℱ (d.progressiveEnergy hT U) := by
  exact DufetelleMath.Probability.progressiveEnergy_adapted hT ℱ U hU

theorem progressiveEnergy_continuous_monotone
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (ω : Ω)
    (hpath : IntegrableOn (fun s=>(d.progressiveRealExtension hT U s ω)^2) (Ioc 0 d.T)) :
    Continuous (fun t=>d.progressiveEnergy hT U t ω) ∧
      Monotone (fun t=>d.progressiveEnergy hT U t ω) := by
  exact DufetelleMath.Probability.progressiveEnergy_continuous_monotone hT U ω hpath

end OriginalLSVCoefficientValues

/-- A continuous increasing energy version with all paths regular, obtained
by replacing a single measurable null set. The filtration augmentation is
constructed explicitly and no initial completeness is assumed. -/
theorem exists_regular_energy_version {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [OrderBot ι] [TopologicalSpace ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (A : ι→Ω→ℝ) (ha : StronglyAdapted ℱ A)
    (hp : ∀ᵐω∂μ,Continuous (A · ω) ∧ Monotone (A · ω) ∧ A ⊥ ω=0) :
    ∃B : ι→Ω→ℝ,StronglyAdapted (relativeCompletedFiltration μ ℱ) B ∧
      (∀ω,Continuous (B · ω) ∧ Monotone (B · ω) ∧ B ⊥ ω=0) ∧
      (∀ᵐω∂μ,∀t,B t ω=A t ω) := by
  exact DufetelleMath.Probability.exists_adapted_version_of_ae_path_property μ ℱ ha
    (fun path => Continuous path ∧ Monotone path ∧ path ⊥ = 0) hp
    (fallback := fun _ => 0) ⟨continuous_const, monotone_const, rfl⟩

end
end LSV
