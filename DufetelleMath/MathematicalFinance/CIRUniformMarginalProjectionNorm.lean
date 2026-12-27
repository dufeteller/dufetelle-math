/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMarginalGraph
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy

/-! Uniform light-energy norm bounds for the marginal and centered projections. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "M" => cirClosedEnergyMarginal hν hr j false
local notation "D" => cirClosedEnergyMarginalDerivative hν hr j false
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

private theorem factorMoment_component_bound {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (i : Fin 3) (u : V) :
    ‖cirClosedEnergyFactorMoment hν hr j false hψ i u‖ ≤ Real.sqrt (∫ y, (ψ y)^2 ∂γ)*‖S[i] u‖ := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j false
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  let L := productL2FactorPairing w hψ
  have hR : ‖R‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ)
  change ‖L (R (S[i] u))‖ ≤ _
  exact (L.le_of_opNorm_le (norm_productL2FactorPairing_le w hψ) _).trans
    (mul_le_mul_of_nonneg_left (((R.le_of_opNorm_le hR (S[i] u))).trans_eq (one_mul _)) (Real.sqrt_nonneg _))

/-- The factor-constant projection has a common light-energy bound in all price bands. -/
theorem norm_cirClosedConstantMeanLift_light_le : ‖P‖ ≤ Real.sqrt (1+ν/(ν-1)) := by
  have hJ : 0 ≤ ν/(ν-1) := div_nonneg (ν₀).le (sub_nonneg.mpr hν.le)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  have hM : ‖M u‖ ≤ ‖u‖ := by
    let h₁ : MemLp (fun _ : ℝ => (1 : ℝ)) 2 γ := memLp_const 1
    have he : M u = cirClosedEnergyFactorMoment hν hr j false h₁ 0 u := by
      apply Lp.ext
      have hm := cirClosedEnergyMarginal_ae hν hr j false u
      have hf := cirClosedEnergyFactorMoment_ae hν hr j false h₁ 0 u
      have he : (fun x : ℝ => (cirClosedEnergyFactorMoment hν hr j false h₁ 0 u) x) =ᵐ[w]
          (fun x : ℝ => ∫ y, (S[0] u) (x,y) ∂γ) := by
        filter_upwards [hf] with x hx
        simpa only [one_mul] using hx
      exact hm.trans he.symm
    have hb := factorMoment_component_bound hν hr j h₁ 0 u
    rw [← he] at hb
    simp only [one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one,one_mul] at hb
    exact hb.trans (by simpa only [one_mul] using (S[0]).le_of_opNorm_le (norm_cirClosedEnergyGraph_component_op_le 0) u)
  let ψ (y : ℝ) := (Real.sqrt (rate*y/ν))⁻¹
  have hψ : MemLp ψ 2 γ := cirGammaInverseSqrt_memLp hν hr
  have hv : (∫ y, (ψ y)^2 ∂γ) = ν/(ν-1) := by
    refine (integral_congr_ae ?_).trans (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).2.2
    filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
    change (Real.sqrt (rate*y/ν))⁻¹ ^ 2 = (rate*y/ν)⁻¹
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  have hD : ‖D u‖ ≤ Real.sqrt (ν/(ν-1))*‖u‖ := by
    have hb := factorMoment_component_bound hν hr j hψ 1 u
    change ‖D u‖ ≤ _ at hb
    rw [hv] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using (S[1]).le_of_opNorm_le (norm_cirClosedEnergyGraph_component_op_le 1) u)
      (Real.sqrt_nonneg _))
  have hZero : M (u-P u) = 0 := by
    rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]
  have hDerivZero : D (u-P u) = 0 :=
    cirClosedEnergyCentered_inverseMoment_eq_zero hν hr j false (u-P u) hZero
  have hDP : D (P u) = D u := (sub_eq_zero.mp ((map_sub D u (P u)).symm.trans hDerivZero)).symm
  let p := cirConstantMarginalProjection hν hr j false u
  have hEq : ‖P u‖^2 = ‖M u‖^2+‖D u‖^2 := by
    have h := cirConstantMarginalGraph_light_norm_sq hν hr j p
    change ‖P u‖^2 = ‖M (P u)‖^2+‖D (P u)‖^2 at h
    simpa only [cirClosedConstantMeanLift_marginal,hDP] using h
  apply le_of_sq_le_sq _ (by positivity)
  rw [hEq,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ‖u‖^2+(Real.sqrt (ν/(ν-1))*‖u‖)^2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hM 2) (pow_le_pow_left₀ (norm_nonneg _) hD 2)
    _ = _ := by rw [mul_pow,Real.sq_sqrt hJ]; ring

/-- Centering the full graph costs a uniform factor depending only on the gamma shape. -/
theorem norm_cirClosedConstantCenter_light_le :
    ‖ContinuousLinearMap.id ℝ V-P‖ ≤ 1+Real.sqrt (1+ν/(ν-1)) :=
  (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
    (norm_cirClosedConstantMeanLift_light_le hν hr j))

end DufetelleMath.MathematicalFinance
