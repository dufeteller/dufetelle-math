/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaNorm
import Foundations.MeasureTheory.FactorPairingProfileIncrement
import DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms

/-! Stability of the original-gamma marginal after changing the physical tilt. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirMovingMarginalIncrementGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0

/-- The factor-moment gap costs at most the square norm of the profile gap
times the graph norm of the state at either stationary weight. -/
theorem norm_cirClosedEnergyFactorMoment_sub_profile_le {a b : ℝ → ℝ}
    (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) (i : Fin 3) (u : V) :
    ‖cirClosedEnergyFactorMoment hν hr j heavy ha i u-cirClosedEnergyFactorMoment hν hr j heavy hb i u‖ ≤
      ‖(ha.sub hb).toLp (a-b)‖*‖u‖ := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μe := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  let D := cirClosedEnergyGraph_component ν rate μe i
  let F := productL2FactorPairing w ha-productL2FactorPairing w hb
  change ‖F (R (D u))‖ ≤ _
  have hR : ‖R‖ ≤ 1 := by
    simpa [R] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  have hU : ‖R (D u)‖ ≤ ‖u‖ := by
    have h₀ := R.le_of_opNorm_le hR (D u)
    have h₁ := D.le_of_opNorm_le (norm_cirClosedEnergyGraph_component_op_le i) u
    simp only [one_mul] at h₀ h₁
    exact h₀.trans h₁
  exact ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (norm_productL2FactorPairing_sub_profile_le w ha hb) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hU (norm_nonneg _))

/-- Removing the exponential tilt before taking the marginal is the
original-gamma moment against the inverse exponential profile. -/
theorem cirClosedEnergyMarginal_inverseTilt_eq_factorMoment (α : ℝ) (hα : 0 ≤ α) (u : V) :
    M (cirEnergyGraph_inverseTilt hν hr j heavy α hα u) =
      cirClosedEnergyFactorMoment hν hr j heavy (memLp_cirInverseTilt_gamma (lt_trans zero_lt_one hν) hr α hα) 0 u := by
  let v := cirEnergyGraph_inverseTilt hν hr j heavy α hα u
  let d (y : ℝ) := Real.exp (-α*y/2)
  have h₁ : S v =ᵐ[μe] fun z => d z.2*S u z := by
    change S (cirEnergyGraph_inverseTilt hν hr j heavy α hα u) =ᵐ[μe] _
    unfold cirEnergyGraph_inverseTilt
    refine (cirClosedEnergyGraph_mulFactor_value_ae hν hr j heavy _ _ _ _ u).trans ?_
    exact ae_of_all _ fun z => by
      change Real.exp ((-α/2)*z.2)*S u z = Real.exp (-α*z.2/2)*S u z
      rw [show (-α/2)*z.2 = -α*z.2/2 by ring]
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hA := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  apply Lp.ext
  filter_upwards [cirClosedEnergyMarginal_ae hν hr j heavy v,
    cirClosedEnergyFactorMoment_ae hν hr j heavy (memLp_cirInverseTilt_gamma (lt_trans zero_lt_one hν) hr α hα) 0 u,
    Measure.ae_ae_of_ae_prod (hA.ae_eq h₁)] with x hm hf he
  change M v x = _ at hm
  change cirClosedEnergyFactorMoment hν hr j heavy _ 0 u x = _ at hf
  rw [hm,hf]
  exact integral_congr_ae he

/-- The price marginal has a uniform Lipschitz bound in the gamma tilt
through zero. -/
theorem norm_cirClosedEnergyMarginal_inverseTilt_sub_le (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (u : V) :
    ‖M (cirEnergyGraph_inverseTilt hν hr j heavy α hα u)-M (cirEnergyGraph_inverseTilt hν hr j heavy β hβ u)‖ ≤
      ((|α-β|/2)*‖(memLp_cirGammaFactor (lt_trans zero_lt_one hν) hr).toLp (fun y : ℝ => y)‖)*‖u‖ := by
  rw [cirClosedEnergyMarginal_inverseTilt_eq_factorMoment,cirClosedEnergyMarginal_inverseTilt_eq_factorMoment]
  let hA := memLp_cirInverseTilt_gamma (lt_trans zero_lt_one hν) hr α hα
  let hB := memLp_cirInverseTilt_gamma (lt_trans zero_lt_one hν) hr β hβ
  have h := norm_cirClosedEnergyFactorMoment_sub_profile_le hν hr j heavy hA hB 0 u
  rw [MemLp.toLp_sub hA hB] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (norm_cirInverseTiltGammaClass_sub_le (lt_trans zero_lt_one hν) hr α β hα hβ) (norm_nonneg _))

end DufetelleMath.MathematicalFinance
