/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMarginalGraph
import Foundations.MeasureTheory.ProductL2TensorAdjoint
import DufetelleMath.MathematicalFinance.CIRLightFluxMarginalZero
import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift
import Foundations.Analysis.BochnerScalarMultiplication

/-! The projected physical CIR flux load in the scalar marginal equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirScalarSourceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirScalarSourceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The scalar marginal load pairs the gamma mean of the horizontal
physical flux with the scored scalar price gradient. -/
noncomputable def cirScalarMarginalFluxSource (L : B) : (H₂ × H₂) →L[ℝ] W →L[ℝ] ℝ :=
  let X : W →L[ℝ] H := ((D)+((bochnerScalarMul L).comp (M))).comp (K).subtypeL
  let F := (cirLightFluxGammaMoment hν hr j).comp (ContinuousLinearMap.fst ℝ H₂ H₂)
  (((ContinuousLinearMap.compL ℝ W H ℝ).flip X).comp (innerSL ℝ)).comp F

/-- Restricting the full physical source to constant-in-factor tests
recovers precisely the scalar marginal flux source. -/
theorem cirPhysicalFluxPairSource_constantMarginal (L : B₂) (L₀ : B)
    (hL : L =ᵐ[μe] fun z => L₀ z.1) (f : H₂ × H₂) (u : W) :
    cirPhysicalFluxPairSource hν hr j false L 0 f u.val =
      cirScalarMarginalFluxSource hν hr j L₀ f u := by
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have hμ : μe = ((w).prod γ) := by
    change (w).prod (γ.withDensity _) = _
    simp
  have hDom : (w).prod γ ≤ (1 : ℝ≥0∞) • μe := by rw [← hμ,one_smul]
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hDom
  let ω (y : ℝ) := Real.sqrt (rate*y/ν)
  let hω : MemLp ω 2 γ := (cirGammaFactorMoment_memLp hν hr).2
  let X := cirEnergyFluxTestCoordinate hν hr j false false (Lp.aestronglyMeasurable L) (ae_norm_le_boundedBochnerClass L)
  let Y := cirFluxTestScoreCoefficientMap hν hr j false true
  let s := M u.val
  let p := D u.val + bochnerScalarMul L₀ s
  change inner ℝ f.1 (X u.val) + inner ℝ f.2 ((S 2 + Y 0) u.val) =
    inner ℝ (cirLightFluxGammaMoment hν hr j f.1) p
  rw [map_zero,add_zero,cirConstantMarginalGraph_factorGradient_zero hν hr j false u,inner_zero_right,add_zero]
  have hR (g : H₂) : R g =ᵐ[(w).prod γ] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hDom g
  have hM : cirLightFluxGammaMoment hν hr j f.1 = productL2FactorPairing w hω (R f.1) := rfl
  have hX : R (X u.val) = productL2TensorRight w hω p := by
    have hAC := (Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j false))
    have hstate := hAC.ae_eq (cirConstantMarginalGraph_component_ae hν hr j false u 0)
    have hgrad := hAC.ae_eq (cirConstantMarginalGraph_component_ae hν hr j false u 1)
    have hXX := hAC.ae_eq (cirEnergyFluxTestCoordinate_ae hν hr j false false
      (Lp.aestronglyMeasurable L) (ae_norm_le_boundedBochnerClass L) u.val)
    have hProj := Measure.quasiMeasurePreserving_fst (μ := w) (ν := γ)
    apply Lp.ext
    filter_upwards [hR (X u.val),hAC.ae_eq hL,hstate,hgrad,hXX,productL2TensorRight_ae w hω p,
      hProj.ae_eq_comp (Lp.coeFn_add (D u.val) (bochnerScalarMul L₀ s)),
      hProj.ae_eq_comp (bochnerScalarMul_ae L₀ s)] with z hz hLz hsz hdz hXz hT hp hmul
    change R (X u.val) z = _ at hz
    change X u.val z = S 1 u.val z+L z*ω z.2*S 0 u.val z at hXz
    change S 0 u.val z = s z.1 at hsz
    change S 1 u.val z = ω z.2*D u.val z.1 at hdz
    change p z.1 = D u.val z.1+bochnerScalarMul L₀ s z.1 at hp
    change bochnerScalarMul L₀ s z.1 = L₀ z.1*s z.1 at hmul
    rw [hz,hT,hXz,hsz,hdz,hLz,hp,hmul]
    ring
  have hInner : inner ℝ f.1 (X u.val) = inner ℝ (R f.1) (R (X u.val)) := by
    rw [L2.inner_def,L2.inner_def]
    change (∫ z, inner ℝ (f.1 z) (X u.val z) ∂μe) = _
    calc
      _ = ∫ z, inner ℝ (f.1 z) (X u.val z) ∂(w).prod γ :=
        congrArg (fun m => ∫ z, inner ℝ (f.1 z) (X u.val z) ∂m) hμ
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hR f.1,hR (X u.val)] with z hF hT
        rw [show R f.1 z = _ from hF,show R (X u.val) z = _ from hT]
  rw [hM,hInner,hX,inner_productL2TensorRight_eq_factorPairing w hω]

end DufetelleMath.MathematicalFinance
