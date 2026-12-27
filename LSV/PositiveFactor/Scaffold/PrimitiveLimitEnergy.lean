/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitivePhysicalFluxes
import LSV.PositiveFactor.Scaffold.SameLawRegularity

/-! pass the actual factor energy to the limiting logarithmic
coefficient, then invoke the physical Sobolev transport. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
variable (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
variable {q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ}

/-- Use a strictly positive completion outside the active time domain.
Only on that null complement is the value of s changed. -/
def PositiveInput.limitS (w : PositiveSpaceTime) : ℝ :=
  positiveSafeS (F.coefficients 0) F.s (w.1,Real.exp w.2.2)

theorem PositiveInput.limitS_measurable : Measurable F.limitS :=
  (positive_safe_s_measurable (F.coefficients 0) F.s F.s_measurable).comp
    (measurable_fst.prodMk measurable_snd.snd.exp)

theorem PositiveInput.limitS_pos (w : PositiveSpaceTime) : 0 < F.limitS w :=
  positive_safe_s_pos (F.coefficients 0) F.s F.s_pos w.1 _ (Real.exp_pos _)

theorem PositiveInput.limitS_eq (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 A.T) :
    F.limitS w = F.s (w.1,Real.exp w.2.2) := by
  unfold PositiveInput.limitS positiveSafeS
  exact if_pos ht

def PositiveInput.outerInvLogVariance (n : ℕ) (w : PositiveSpaceTime) : ℝ :=
  ((F.coefficients n).eta (w.1,w.2.2))⁻¹^2

def PositiveInput.targetInvLogVariance (w : PositiveSpaceTime) : ℝ :=
  (F.limitS w^2/Real.exp w.2.2)⁻¹

theorem PositiveInput.primitive_inverse_log_flux (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T
      (fun n w => F.outerInvLogVariance (C.index n) w*F.outerDensity μ I (C.index n) w)
      (fun w => C.density w/(F.limitS w^2/Real.exp w.2.2)) := by
  let K := 3*Real.exp (P.lambda*Real.log 2)/P.sMinus
  have hK : 0 ≤ K := div_nonneg (by positivity) P.sMinus_pos.le
  have hn (n : ℕ) : Measurable (F.outerInvLogVariance n) :=
    (measurable_inv.comp ((F.coefficients n).eta_measurable.comp
      (measurable_fst.prodMk measurable_snd.snd))).pow_const 2
  have hg : Measurable F.targetInvLogVariance :=
    measurable_inv.comp ((F.limitS_measurable.pow_const 2).div measurable_snd.snd.exp)
  have ht : ∀ᵐ w ∂positiveCylinder A.T,
      Tendsto (fun n => F.outerInvLogVariance (C.index n) w) atTop (𝓝 (F.targetInvLogVariance w)) := by
    filter_upwards [positive_cylinder_time A.T] with w hw
    have h := positive_inverse_log_diffusion_tendsto (F.s (w.1,Real.exp w.2.2)) (Real.exp w.2.2)
      (F.s_pos w.1 hw _ (Real.exp_pos _)) (Real.exp_pos _)
      (fun n => epsilon (C.index n)) (positive_epsilon_tendsto_zero.comp C.strict_index.tendsto_atTop)
      (fun n => (epsilon_pos (C.index n)).le)
    unfold PositiveInput.targetInvLogVariance
    rw [F.limitS_eq w hw,inv_div]
    simpa only [PositiveInput.outerInvLogVariance,PositiveInput.coefficients,PositiveInput.logEta,inv_pow] using h
  have hdom (n : ℕ) (t : ℝ) (ht : t∈Icc 0 A.T) (z : ℝ×ℝ) :
      (F.outerInvLogVariance n (t,z))^2 ≤ K^4*(Real.exp (0*z.2)+Real.exp ((4*(1+P.lambda))*z.2)) := by
    have hb := F.logEta_inverse_envelope n t ht z.2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hb 4
    have he : (K*Real.exp ((1+P.lambda)*max z.2 0))^4 =
        K^4*Real.exp ((4*(1+P.lambda))*max z.2 0) := by
      rw [mul_pow,← Real.rpow_natCast (Real.exp ((1+P.lambda)*max z.2 0)) 4,
        positive_exp_rpow]
      simp only [Nat.cast_ofNat, mul_assoc]
    have h4' : (F.outerInvLogVariance n (t,z))^2 ≤ K^4*Real.exp ((4*(1+P.lambda))*max z.2 0) := by
      change (((F.logEta n (t,z.2))⁻¹)^2)^2 ≤ _
      rw [← he]
      simpa only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using h4
    refine h4'.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ K^4)
    rw [zero_mul,Real.exp_zero]
    by_cases hz : 0 ≤ z.2
    · rw [max_eq_left hz]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_right (le_of_not_ge hz),mul_zero,Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hflux := F.primitive_square_envelope_L1 μ I C F.outerInvLogVariance F.targetInvLogVariance
    0 (4*(1+P.lambda)) (K^4) (by linarith [P.nu_gt_one])
    (by linarith [P.nu_gt_one,P.lambda_nonneg]) (by positivity) hn hg ht hdom
  apply positive_flux_congr hflux
  · exact ae_of_all _ (fun w => by
      change (F.limitS w ^ 2 / Real.exp w.2.2)⁻¹ * C.density w =
        C.density w / (F.limitS w ^ 2 / Real.exp w.2.2)
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm)
  · exact fun _ => Filter.EventuallyEq.rfl

/-- Energy on the precise limiting density and coefficient. No moment of
order 2 beta in inverse y is used here. -/
theorem PositiveInput.primitive_limit_factor_energy (C : PrimitiveCommon F μ I q)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    Nonempty (FactorDerivative A.T δ C.density
      (fun w => C.density w/(F.limitS w^2/Real.exp w.2.2))) := by
  obtain ⟨H,hH,hbudget⟩ := F.primitive_source_budget μ I
  obtain ⟨B,hB,hD⟩ := F.selected_factor_energy_tail μ I F.sourceDerivatives H hH hbudget
    F.sourceDerivatives_price_zero δ hδ hδT
  choose D hD using hD
  let cn := fun n w => F.outerInvLogVariance (C.index n) w*F.outerDensity μ I (C.index n) w
  have ha (w : PositiveSpaceTime) : 0 < F.limitS w^2/Real.exp w.2.2 :=
    div_pos (sq_pos_of_pos (F.limitS_pos w)) (Real.exp_pos _)
  obtain ⟨G,_⟩ := positive_factor_energy_on_common_limit C δ hδ
    (fun w => F.limitS w^2/Real.exp w.2.2) ha cn
    (fun n => (F.selected μ I F.sourceDerivatives n).curve.integrable)
    (F.primitive_inverse_log_flux μ I C)
    (fun n w => mul_nonneg (sq_nonneg _) ((F.selected μ I F.sourceDerivatives (C.index n)).curve.nonnegative w))
    (fun n => D (C.index n)) B (fun n => hD (C.index n))
  exact ⟨G⟩

/-- Physical Sobolev regularity on exactly the common physical law. The
remaining primitive hypotheses are just those in PositiveInput and
PositiveInitialData; C is the specific witness extracted in lot J. -/
theorem PositiveInput.primitive_same_law_sobolev (C : PrimitiveCommon F μ I q) :
    PositiveSobolevRegularity A.T P.nu P.gstar (physicalOccupationDensity C.density) := by
  apply positive_same_law_sobolev C P.nu P.gamma P.omega P.sMinus P.lambda
    P.threshold P.sMinus_pos P.lambda_nonneg F.limitS F.limitS_measurable F.limitS_pos
  · filter_upwards [positive_cylinder_time A.T] with w hw
    rw [F.limitS_eq w hw]
    exact (F.P2_values w.1 hw _ (Real.exp_pos _)).1
  · exact F.primitive_limit_occupation_moment μ I q C
  · exact F.primitive_limit_factor_energy μ I C
  · exact F.primitive_limit_price_root μ I q C

end
end LSV.PositiveFactor.Scaffold
