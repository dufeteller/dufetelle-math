/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2FactorPairingBilinear
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import Foundations.Analysis.BochnerOperatorFamilyJetNorm

/-! Gamma moments of a physical state against bounded time-varying profiles. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirVariableMomentOpGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVariableMomentOpSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "A" => (Lp ℝ 2 γ : Type)

/-- The physical moment is jointly bounded in the original gamma profile
and the state, with a constant independent of the localization center. -/
noncomputable def cirVariableGammaMoment (i : Fin 3) : A →L[ℝ] V →L[ℝ] H := by
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let F := (Lp ℝ 2 ((w).prod γ) : Type)
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let R : V →L[ℝ] F :=
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ).comp (cirClosedEnergyGraph_component ν rate μ i)
  exact ((ContinuousLinearMap.compL ℝ V F H).flip R).comp (productL2FactorPairingBilinear w γ)

theorem cirVariableGammaMoment_apply (i : Fin 3) (a : A) :
    cirVariableGammaMoment hν hr j heavy i a =
      cirClosedEnergyFactorMoment hν hr j heavy (Lp.memLp a) i := rfl

theorem norm_cirVariableGammaMoment_le (i : Fin 3) : ‖cirVariableGammaMoment hν hr j heavy i‖ ≤ 1 := by
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let F := (Lp ℝ 2 ((w).prod γ) : Type)
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let D : (Lp ℝ 2 μ : Type) →L[ℝ] F := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  let S := cirClosedEnergyGraph_component ν rate μ i
  let R := D.comp S
  let M := productL2FactorPairingBilinear w γ
  have hD : ‖D‖ ≤ 1 := by
    simpa only [D,ENNReal.toReal_one,Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  have hR : ‖R‖ ≤ 1 := (D.opNorm_comp_le S).trans
    ((mul_le_mul hD (norm_cirClosedEnergyGraph_component_op_le i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  have hA : ‖M a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using (M.le_of_opNorm_le (norm_productL2FactorPairingBilinear_le w γ) a)
  change ‖(M a).comp R‖ ≤ 1*‖a‖
  exact ((M a).opNorm_comp_le R).trans
    ((mul_le_mul hA hR (norm_nonneg _) (norm_nonneg _)).trans_eq (by simp))

variable {T : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)

/-- A bounded gamma profile field acts pointwise in time on the square-time physical state. -/
noncomputable def cirVariableGammaMomentTime (i : Fin 3) : Lp A ⊤ τ →L[ℝ] Lp V 2 τ →L[ℝ] Lp H 2 τ :=
  (lpTopOperatorFamily τ 2).comp ((cirVariableGammaMoment hν hr j heavy i).compLpL ⊤ τ)

/-- The Bochner moment uses the essential time bound of the gamma profile,
without a localization-dependent factor. -/
theorem norm_cirVariableGammaMomentTime_le (i : Fin 3) (a : Lp A ⊤ τ) (u : Lp V 2 τ) :
    ‖cirVariableGammaMomentTime hν hr j heavy i a u‖ ≤ ‖a‖*‖u‖ := by
  let M := cirVariableGammaMoment hν hr j heavy i
  let P := M.compLpL ⊤ τ
  let R := lpTopOperatorFamily (X := V) (Y := H) τ 2
  have hP : ‖P‖ ≤ 1 := M.norm_compLpL_le.trans (norm_cirVariableGammaMoment_le hν hr j heavy i)
  have he : ‖P a‖ ≤ ‖a‖ := (P.le_of_opNorm_le hP a).trans_eq (one_mul _)
  have hR : ‖R (P a)‖ ≤ ‖a‖ := (norm_lpTopOperatorFamily_apply_le (p := 2) (P a)).trans he
  exact ((R (P a)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

theorem cirVariableGammaMomentTime_ae (i : Fin 3) (a : Lp A ⊤ τ) (u : Lp V 2 τ) :
    cirVariableGammaMomentTime hν hr j heavy i a u =ᵐ[τ]
      fun t => cirClosedEnergyFactorMoment hν hr j heavy (Lp.memLp (a t)) i (u t) := by
  let M := cirVariableGammaMoment hν hr j heavy i
  let F := M.compLpL ⊤ τ a
  filter_upwards [lpTopOperatorFamily_ae F u,M.coeFn_compLpL a] with t ht ht'
  exact ht.trans ((congrArg (fun P : V →L[ℝ] H => P (u t)) ht').trans
    (congrArg (fun P : V →L[ℝ] H => P (u t)) (cirVariableGammaMoment_apply hν hr j heavy i (a t))))

end DufetelleMath.MathematicalFinance
