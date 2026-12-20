import DufetelleMath.MathematicalFinance.CIRLightProjectionFromPricePaths

/-! The physical light evolution preserves the original-gamma centered class for centered loads. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullLightCenteredSolutionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullLightCenteredSolutionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirFullLightCenteredSolutionScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirFullLightCenteredSolutionScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirFullLightCenteredSolutionScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The factor-marginal component of a full light solution vanishes if
its scalar projected source vanishes and the scalar evolution is injective. -/
theorem ae_centered_cirFullLightEvolution_of_centered_load (hT : 0 ≤ T) (a D c L q : C(Θ,B₀))
    (g : G) (f : Lp Y 2 τ) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A := cirFullLightEvolution hν hr ξ j (lift a) (lift D) (lift c) (lift L) (lift q)
    let A₀ := cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a D L q)
    Function.Injective A₀ → A g = f →
    (cirLightMarginalSourceRestriction hν hr j).compLpL 2 τ f = 0 →
    ∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j false (g.val.1 t) = 0 := by
  intro lift A A₀ hInv hg hf
  let p := cirConstantMarginalProjection hν hr j false
  let r := cirLightMarginalSourceRestriction hν hr j
  let P₀ := zeroTraceTimeGraphMap (μ := τ) J J₀ 0 p r (cirLightMarginalMass_projection hν hr j)
  have he : (r.compLpL 2 τ).comp A = A₀.comp P₀ := cirFullLightEvolution_project_of_pricePaths hν hr ξ j hT a D c L q
  have hz : A₀ (P₀ g) = 0 := (DFunLike.congr_fun he.symm g).trans ((congrArg (r.compLpL 2 τ) hg).trans hf)
  have hP : P₀ g = 0 := hInv (hz.trans (map_zero A₀).symm)
  have hs : (p.compLpL 2 τ) g.val.1 = 0 :=
    congrArg (fun u : zeroTraceTimeGraph (μ := τ) J₀ 0 => u.val.1) hP
  filter_upwards [p.coeFn_compLpL g.val.1,Lp.coeFn_zero V₀ 2 τ] with t hp h₀
  have he₀ : (p.compLpL 2 τ) g.val.1 t = 0 := (congrArg (fun u : Lp V₀ 2 τ => u t) hs).trans h₀
  exact (cirConstantMarginalProjection_apply_eq_zero_iff hν hr j false (g.val.1 t)).mp (hp.symm.trans he₀)

end DufetelleMath.MathematicalFinance
