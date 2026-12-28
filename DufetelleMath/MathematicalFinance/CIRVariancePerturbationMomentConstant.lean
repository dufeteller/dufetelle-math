/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVariancePerturbationMomentProfiles
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The spatially constant gamma correction to the perturbed variance denominator. -/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate
local notation "Θ" => Icc (0 : ℝ) T
local notation "B" => (Lp ℝ ⊤ γ : Type)
local notation "A" => (Lp ℝ 2 γ : Type)

private noncomputable def gammaUnit : A :=
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  Lp.const 2 γ 1

private theorem gammaUnit_ae : gammaUnit hν hr =ᵐ[γ] (1 : ℝ → ℝ) := by
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  exact Lp.coeFn_const (p := 2) (μ := γ) (c := (1 : ℝ))

/-- The factor-only correction on the reference density is linear and continuous in the variance change. -/
noncomputable def cirVariancePerturbationReferenceMoment : B →L[ℝ] ℝ :=
  (innerSL ℝ (gammaUnit hν hr)).comp
    ((ContinuousLinearMap.fst ℝ A A).comp (cirVariancePerturbationMomentProfiles hν hr))

theorem cirVariancePerturbationReferenceMoment_apply (e : B) :
    cirVariancePerturbationReferenceMoment hν hr e = ∫ y, (rate*y/ν)*e y ∂γ := by
  let v := (cirVariancePerturbationMomentProfiles hν hr e).1
  change innerSL ℝ (gammaUnit hν hr) v = _
  rw [innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gammaUnit_ae hν hr,cirVariancePerturbationMomentProfiles_ae hν hr e] with y h₁ hv
  have hOne : gammaUnit hν hr y = (1 : ℝ) := h₁
  rw [Real.inner_apply,hOne,hv.1,one_mul]

/-- The nonnegative normalized factor has gamma mass one. Its
variance correction therefore costs exactly the essential-supremum bound. -/
theorem norm_cirVariancePerturbationReferenceMoment_le (e : B) :
    ‖cirVariancePerturbationReferenceMoment hν hr e‖ ≤ ‖e‖ := by
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let m (y : ℝ) := rate*y/ν
  have hm : Integrable m γ :=
    (cirRelativeFactorScalarMomentProfiles hν hr).1.integrable (by norm_num)
  have hMass : (∫ y, m y ∂γ) = 1 :=
    (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  have hBound : ∀ᵐ y ∂γ, ‖m y*e y‖ ≤ ‖e‖*m y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate,ae_norm_le_Lp_top e] with y hy he
    have hm₀ : 0 ≤ m y := div_nonneg (mul_nonneg hr.le hy) (lt_trans zero_lt_one hν).le
    rw [norm_mul,Real.norm_of_nonneg hm₀,mul_comm ‖e‖]
    exact mul_le_mul_of_nonneg_left he hm₀
  rw [cirVariancePerturbationReferenceMoment_apply hν hr]
  exact (norm_integral_le_of_norm_le (hm.const_mul ‖e‖) hBound).trans_eq
    (by rw [integral_const_mul,hMass,mul_one])

/-- The reference correction is continuous in time and has a horizon-independent bound. -/
noncomputable def cirVariancePerturbationReferenceMomentTime (e : C(Θ,B)) : C(Θ,ℝ) :=
  ⟨fun t => cirVariancePerturbationReferenceMoment hν hr (e t),
    (cirVariancePerturbationReferenceMoment hν hr).continuous.comp e.continuous⟩

theorem norm_cirVariancePerturbationReferenceMomentTime_le (e : C(Θ,B)) :
    ‖cirVariancePerturbationReferenceMomentTime hν hr e‖ ≤ ‖e‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg e)).mpr fun t =>
    (norm_cirVariancePerturbationReferenceMoment_le hν hr (e t)).trans (ContinuousMap.norm_coe_le_norm e t)

end DufetelleMath.MathematicalFinance
