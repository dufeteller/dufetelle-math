/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRelativeScalarMomentProfiles
import Foundations.MeasureTheory.LpTopMultiplierContinuity

/-! The two matched factor profiles of a bounded relative variance perturbation. -/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate
local notation "B" => (Lp ℝ ⊤ γ : Type)
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "m" => fun y : ℝ => rate*y/ν
local notation "r" => fun y : ℝ => Real.sqrt (rate*y/ν)

private noncomputable def factorValue : H := (cirRelativeFactorScalarMomentProfiles hν hr).1.toLp m
private noncomputable def factorHorizontal : H := (cirRelativeFactorScalarMomentProfiles hν hr).2.1.toLp r

private theorem factorValue_ae : factorValue hν hr =ᵐ[γ] m :=
  (cirRelativeFactorScalarMomentProfiles hν hr).1.coeFn_toLp

private theorem factorHorizontal_ae : factorHorizontal hν hr =ᵐ[γ] r :=
  (cirRelativeFactorScalarMomentProfiles hν hr).2.1.coeFn_toLp

/-- A bounded factor coefficient multiplies the normalized gamma moment
and its horizontal energy profile through bounded linear maps. -/
noncomputable def cirVariancePerturbationMomentProfiles : B →L[ℝ] H × H :=
  (((ContinuousLinearMap.apply ℝ H) (factorValue hν hr)).comp (lpTopMultiplier γ 2)).prod
    (((ContinuousLinearMap.apply ℝ H) (factorHorizontal hν hr)).comp (lpTopMultiplier γ 2))

/-- The two profiles are the economically relevant products with the
relative variance change and match by one factor square root. -/
theorem cirVariancePerturbationMomentProfiles_ae (b : B) :
    let P := cirVariancePerturbationMomentProfiles hν hr b
    ∀ᵐ y ∂γ, P.1 y = m y*b y ∧ P.2 y = r y*b y ∧ P.2 y*r y = P.1 y := by
  intro P
  have he (f : H) :
      lpTopMultiplier γ 2 b f =ᵐ[γ] fun y => b y*f y :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b) f
  have hMatch := (cirRelativeFactorScalarMomentProfiles hν hr).2.2.1
  filter_upwards [he (factorValue hν hr),he (factorHorizontal hν hr),factorValue_ae hν hr,
    factorHorizontal_ae hν hr,hMatch] with y hP hQ h₁ h₂ hm
  have hP' : P.1 y = m y*b y := hP.trans ((congrArg (b y * ·) h₁).trans (mul_comm _ _))
  have hQ' : P.2 y = r y*b y := hQ.trans ((congrArg (b y * ·) h₂).trans (mul_comm _ _))
  refine ⟨hP',hQ',?_⟩
  rw [hP',hQ']
  change Real.sqrt (rate*y/ν)*b y*Real.sqrt (rate*y/ν) = rate*y/ν*b y
  calc
    _ = (r y*r y)*b y := by ring
    _ = _ := congrArg (·*b y) hm

private theorem norm_gammaProfile_eq_of_integral {f : ℝ → ℝ} (h : MemLp f 2 γ) :
    ‖h.toLp f‖ = Real.sqrt (∫ y, (f y)^2 ∂γ) := by
  let F := h.toLp f
  have he : ‖F‖^2 = ∫ y, (f y)^2 ∂γ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (h.coeFn_toLp.mono fun y hy => by
      change inner ℝ (F y) (F y) = _
      rw [Real.inner_apply,hy]
      exact (sq (f y)).symm)
  exact (Real.sqrt_sq (norm_nonneg F)).symm.trans (congrArg Real.sqrt he)

/-- The marked normalized moment and horizontal profile cost respectively
`√(1+1/ν)` and one times the essential supremum of the perturbation. -/
theorem norm_cirVariancePerturbationMomentProfiles_le (b : B) :
    let P := cirVariancePerturbationMomentProfiles hν hr b
    ‖P.1‖ ≤ Real.sqrt (1+1/ν)*‖b‖ ∧ ‖P.2‖ ≤ ‖b‖ := by
  intro P
  have h := cirRelativeFactorScalarMomentProfiles hν hr
  have hM : ‖factorValue hν hr‖ = Real.sqrt (1+1/ν) :=
    (norm_gammaProfile_eq_of_integral h.1).trans (congrArg Real.sqrt h.2.2.2.1)
  have hR : ‖factorHorizontal hν hr‖ = 1 :=
    (norm_gammaProfile_eq_of_integral h.2.1).trans ((congrArg Real.sqrt h.2.2.2.2).trans Real.sqrt_one)
  change ‖lpTopMultiplier γ 2 b (factorValue hν hr)‖ ≤ _ ∧
    ‖lpTopMultiplier γ 2 b (factorHorizontal hν hr)‖ ≤ _
  refine ⟨?_,?_⟩
  · rw [mul_comm,← hM]
    exact ((lpTopMultiplier γ 2 b).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (lpTopMultiplier_apply_norm_le b) (norm_nonneg _))
  · exact ((lpTopMultiplier γ 2 b).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (lpTopMultiplier_apply_norm_le b) (norm_nonneg _)).trans_eq (by rw [hR,mul_one]))

end DufetelleMath.MathematicalFinance
