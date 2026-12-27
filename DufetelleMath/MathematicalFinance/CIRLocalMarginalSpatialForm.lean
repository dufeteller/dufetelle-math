/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarginalLiftSpatialFlux
import DufetelleMath.MathematicalFinance.CIRScalarMarginalSource
import DufetelleMath.MathematicalFinance.CIRLightMarginalFluxProjection
import DufetelleMath.MathematicalFinance.CIRCenteredFormConstantTest

/-! The exact scalar spatial equation of the factor-constant marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalMarginalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalMarginalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "W" => (K : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "H₂" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "B₂" => (Lp ℝ ⊤ μe : Type)
local notation "M" => cirClosedEnergyMarginal hν hr j false
local notation "D" => cirClosedEnergyMarginalDerivative hν hr j false
local notation "S" => cirClosedEnergyGraph_component ν rate μe
local notation "P" => cirClosedConstantMeanLift hν hr j false

/-- The full linearized spatial form applies the centered current to the
centered part of the state and the actual local current to its marginal lift. -/
noncomputable def cirFullLinearizedSpatialForm (ξ : ℝ) (a b c L q : B₂) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (cirLinearizedSpatialForm hν hr ξ j false a b c L 0 q).comp (ContinuousLinearMap.id ℝ V-P) +
    (cirLocalSpatialForm hν hr ξ j false a b c L 0 q).comp (P)

/-- The full form agrees with the centered linearized form on zero-original-gamma-marginal states. -/
theorem cirFullLinearizedSpatialForm_on_centered (ξ : ℝ) (a b c L q : B₂) (u : V) (hu : M u = 0) :
    cirFullLinearizedSpatialForm hν hr j ξ a b c L q u = cirLinearizedSpatialForm hν hr ξ j false a b c L 0 q u := by
  have hP := cirClosedConstantMeanLift_eq_zero hν hr j false u hu
  simp only [cirFullLinearizedSpatialForm,add_apply,ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,hP,sub_zero,map_zero,add_zero]

/-- On factor-constant states the full form applies the physical local current. -/
theorem cirFullLinearizedSpatialForm_on_marginal (ξ : ℝ) (a b c L q : B₂) (u : W) :
    cirFullLinearizedSpatialForm hν hr j ξ a b c L q u.val =
      cirLocalSpatialForm hν hr ξ j false a b c L 0 q u.val := by
  have hP := (mem_cirConstantMarginalGraph_iff hν hr j false _).mp u.property
  simp only [cirFullLinearizedSpatialForm,add_apply,ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,hP,sub_self,map_zero,zero_add]

/-- Restricting the physical local form to factor-constant trial and test
states yields the scored scalar price weak form and its reaction term. -/
theorem cirLocalSpatialForm_on_constantMarginals (ξ : ℝ) (a b c L q : B₂) (a₀ b₀ c₀ L₀ q₀ : B)
    (ha : a =ᵐ[μe] fun z => a₀ z.1) (hb : b =ᵐ[μe] fun z => b₀ z.1)
    (hc : c =ᵐ[μe] fun z => c₀ z.1) (hL : L =ᵐ[μe] fun z => L₀ z.1)
    (hq : q =ᵐ[μe] fun z => q₀ z.1) (u v : W) :
    cirLocalSpatialForm hν hr ξ j false a b c L 0 q u.val v.val =
      inner ℝ (cirMarginalScalarFlux hν hr j false a₀ b₀ u)
        (D v.val + bochnerScalarMul L₀ (M v.val)) +
      ∫ x, q₀ x*M u.val x*M v.val x ∂w := by
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have he : μe = (w).prod γ := by
    change (w).prod (γ.withDensity _) = _
    simp
  let F := cirLocalHorizontalFlux hν hr j false a b c u.val
  let X := cirEnergyFluxTestCoordinate hν hr j false false (Lp.aestronglyMeasurable L) (ae_norm_le_boundedBochnerClass L)
  let Y := cirEnergyFluxTestCoordinate hν hr j false true (Lp.aestronglyMeasurable (0 : B₂))
    (ae_norm_le_boundedBochnerClass (0 : B₂))
  let C := cirScalarMarginalFluxSource hν hr j L₀
  have hLoad : cirEnergyFluxFunctional F (0 : H₂) X Y v.val = C (F,0) v :=
    cirPhysicalFluxPairSource_constantMarginal hν hr j L L₀ hL (F,0) v
  have hM : cirLightFluxGammaMoment hν hr j F = cirMarginalScalarFlux hν hr j false a₀ b₀ u := by
    change cirLightFluxGammaMoment hν hr j (cirLocalHorizontalFlux hν hr j false a b c u.val) = _
    rw [cirLocalHorizontalFlux_constantMarginal_split hν hr j false a b c a₀ b₀ c₀ ha hb hc u,map_add,
      cirLightFluxGammaMoment_rankOneFactorLift,cirLightFluxGammaMoment_centeredMarginalFluxLift,add_zero]
  have hVert := cirConstantMarginalGraph_factorGradient_zero hν hr j false u
  rw [cirLocalSpatialForm_integral]
  have hFlux :
      (∫ z, F z*(S 1 v.val z+L z*Real.sqrt (rate*z.2/ν)*S 0 v.val z) +
          (ξ^2/2*S 2 u.val z)*(S 2 v.val z+(0 : B₂) z*Real.sqrt z.2*S 0 v.val z) ∂μe) =
        cirEnergyFluxFunctional F (0 : H₂) X Y v.val := by
    rw [cirEnergyFluxFunctional_integral]
    apply integral_congr_ae
    filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j false false
      (Lp.aestronglyMeasurable L) (ae_norm_le_boundedBochnerClass L) v.val,
      Lp.coeFn_zero ℝ 2 μe] with z hx hz
    change X v.val z = _ at hx
    rw [hx,hVert,hz]
    simp
  change (∫ z, F z*(S 1 v.val z+L z*Real.sqrt (rate*z.2/ν)*S 0 v.val z) +
      (ξ^2/2*S 2 u.val z)*(S 2 v.val z+(0 : B₂) z*Real.sqrt z.2*S 0 v.val z) ∂μe) +
      (∫ z, q z*S 0 u.val z*S 0 v.val z ∂μe) = _
  rw [hFlux,hLoad]
  have hC : C (F,0) v = inner ℝ (cirMarginalScalarFlux hν hr j false a₀ b₀ u)
      (D v.val + bochnerScalarMul L₀ (M v.val)) := by
    change inner ℝ (cirLightFluxGammaMoment hν hr j F) (D v.val + bochnerScalarMul L₀ (M v.val)) = _
    rw [hM]
  rw [hC]
  congr 1
  calc
    _ = ∫ z : ℝ × ℝ, q₀ z.1*M u.val z.1*M v.val z.1 ∂μe := by
      apply integral_congr_ae
      filter_upwards [hq,cirConstantMarginalGraph_component_ae hν hr j false u 0,
        cirConstantMarginalGraph_component_ae hν hr j false v 0] with z hz hu hv
      change S 0 u.val z = M u.val z.1 at hu
      change S 0 v.val z = M v.val z.1 at hv
      rw [hz,hu,hv]
    _ = ∫ z : ℝ × ℝ, (q₀ z.1*M u.val z.1*M v.val z.1)*(1 : ℝ) ∂(w).prod γ := by
      simpa only [mul_one] using
        congrArg (fun m => ∫ z : ℝ × ℝ, q₀ z.1*M u.val z.1*M v.val z.1 ∂m) he
    _ = _ := by
      rw [integral_prod_mul (fun x => q₀ x*M u.val x*M v.val x) (fun _ : ℝ => (1 : ℝ))]
      simp

end DufetelleMath.MathematicalFinance
