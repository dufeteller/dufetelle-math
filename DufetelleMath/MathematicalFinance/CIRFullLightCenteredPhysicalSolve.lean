import DufetelleMath.MathematicalFinance.CIRCenteredPhysicalFluxLoad
import DufetelleMath.MathematicalFinance.CIRFullLightCenteredSolution
import DufetelleMath.MathematicalFinance.CIRTimePivotMarginal

/-! Preservation of the original gamma marginal by the full light physical solve. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredPhysicalSolveGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredPhysicalSolveGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "B₀" => (Lp ℝ ⊤ w : Type)

/-- A centered physical flux keeps the full light solution centered both in
the energy state and in the original-gamma observation of its continuous pivot. -/
theorem centered_cirFullLightEvolution_of_centered_physical_flux (hT : 0 ≤ T)
    (a D c L q : C(Θ,B₀)) (f : Lp (H × H) 2 τ) (g : G) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A := cirFullLightEvolution hν hr ξ j (lift a) (lift D) (lift c) (lift L) (lift q)
    let A₀ := cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a D L q)
    let F := cirBochnerTranslatedFluxLoad hν hr j false (lift L) 0 f 0
    Function.Injective A₀ → A g = F →
    (∀ᵐ t ∂τ, cirLightFluxGammaMoment hν hr j (f t).1 = 0) →
    (∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j false (g.val.1 t) = 0) ∧
      (∀ t : Θ, cirEnergyPivotMarginal hν hr j false (zeroTracePivotTrace hT S g t) = 0) := by
  intro lift A A₀ F hInv hg hf
  have hF := cirLightPhysicalFluxLoad_scalar_zero_of_gammaMoment_zero hν hr j hT L f hf
  have hState := ae_centered_cirFullLightEvolution_of_centered_load hν hr ξ j hT a D c L q g F hInv hg hF
  exact ⟨hState,cirEnergyPivotMarginal_zeroTrace_of_ae hν hr j false hT g hState⟩

end DufetelleMath.MathematicalFinance
