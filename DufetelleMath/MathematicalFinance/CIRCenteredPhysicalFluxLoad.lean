import DufetelleMath.MathematicalFinance.CIRLightProjectionFromPricePaths
import DufetelleMath.MathematicalFinance.CIRScalarMarginalSource
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad

/-! The physical light Bochner load of a centered horizontal flux has zero scalar marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredPhysicalFluxLoadGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredPhysicalFluxLoadGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S₀" => (cirClosedEnergyMarginal hν hr j false).comp (K₀).subtypeL
local notation "D₀" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K₀).subtypeL

noncomputable local instance cirCenteredPhysicalFluxLoadScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirCenteredPhysicalFluxLoadScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirCenteredPhysicalFluxLoadScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- A raw normalized physical source with zero original-gamma horizontal
flux moment produces zero scalar forcing. The vertical flux contribution
vanishes on the factor-constant tests. -/
theorem cirLightPhysicalFluxLoad_scalar_zero_of_gammaMoment_zero (hT : 0 ≤ T) (L : C(Θ,B₀))
    (f : Lp (H × H) 2 τ)
    (hF : ∀ᵐ t ∂τ, cirLightFluxGammaMoment hν hr j (f t).1 = 0) :
    let L₁ := cirLightBochnerPriceCoefficient hν hr j hT L
    let F := cirBochnerTranslatedFluxLoad hν hr j false L₁ 0 f 0
    (cirLightMarginalSourceRestriction hν hr j).compLpL 2 τ F = 0 := by
  intro L₁ F
  let r := cirLightMarginalSourceRestriction hν hr j
  let L₀ := fun t => L (projIcc 0 T hT t)
  apply Lp.ext
  filter_upwards [r.coeFn_compLpL F,Lp.coeFn_zero Y₀ 2 τ,
    cirBochnerTranslatedFluxLoad_ae hν hr j false L₁ 0 f 0,
    cirLightBochnerPriceCoefficient_ae hν hr j hT L,hF,Lp.coeFn_zero B ⊤ τ] with t hp hz hF' hL ht h0
  have he : F t = cirPhysicalFluxPairSource hν hr j false (L₁ t) 0 (f t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply,
      show (0 : W) t = 0 from h0] using hF'
  have he₀ : r (F t) = 0 := by
    ext v : 1
    have hc : r (F t) v = cirScalarMarginalFluxSource hν hr j (L₀ t) (f t) v := by
      change F t v.val = _
      exact (DFunLike.congr_fun he v.val).trans
        (cirPhysicalFluxPairSource_constantMarginal hν hr j (L₁ t) (L₀ t) hL (f t) v)
    have hzero : cirScalarMarginalFluxSource hν hr j (L₀ t) (f t) v = 0 := by
      change inner ℝ (cirLightFluxGammaMoment hν hr j (f t).1)
        (cirClosedEnergyMarginalDerivative hν hr j false v.val+
          bochnerScalarMul (L₀ t) (cirClosedEnergyMarginal hν hr j false v.val)) = 0
      rw [ht,inner_zero_left]
    exact hc.trans (hzero.trans (zero_apply v).symm)
  exact hp.trans (he₀.trans hz.symm)

end DufetelleMath.MathematicalFinance
