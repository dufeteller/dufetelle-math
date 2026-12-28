/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankSection
import DufetelleMath.MathematicalFinance.CIRMovingRankObservation

/-! Reconstruction of the conjugated rank-one flux at either stationary
weight, with uniform smallness of the difference from the zero tilt. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem norm_rank_difference {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T S : Z →L[ℝ] H) (P Q : H →L[ℝ] Z)
    {b A B C : ℝ} (hT : ‖T-S‖ ≤ b*A) (hS : ‖S‖ ≤ C)
    (hP : ‖P‖ ≤ 1) (hQ : ‖P-Q‖ ≤ b*B) :
    ‖T.comp P - S.comp Q‖ ≤ b*(A+C*B) := by
  have he : T.comp P - S.comp Q = (T-S).comp P + S.comp (P-Q) := by
    ext1 x
    simp only [sub_apply,ContinuousLinearMap.comp_apply,
      add_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ := ((T-S).opNorm_comp_le P).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hP).trans hT)
  have h₂ := (S.opNorm_comp_le (P-Q)).trans
    (mul_le_mul hS hQ (norm_nonneg _) ((norm_nonneg _).trans hS))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "γ" => gammaMeasure ν rate
local notation "q" => zero_lt_one.trans hν
local notation "L[" b "," h "]" => cirMovingRankSection hν hr j heavy b h
local notation "P[" b "," h "]" => cirMovingRankObservation hν hr j heavy b h
local notation "T" => cirRankOneFactorLift hν hr j heavy false
local notation "Q" => cirPivotFactorPairing hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2

/-- The factor-moment operator in the price current, conjugated to a
fixed pivot. The observation and section have opposite half tilts. -/
noncomputable def cirMovingRankFlux (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ rate/4) : H →L[ℝ] H :=
  (L[b,by linarith]).comp P[b,hb]

/-- The perturbation coefficient depends on the factor parameters and
the weight only. -/
noncomputable def cirMovingRankFluxCost : ℝ :=
  cirRankProfileCost (memLp_cirRankProfileEnvelope q hr heavy) +
    Real.sqrt (1+(ν+1)/rate) * cirRankProfileCost (memLp_cirRankProfileEnvelope_light q hr)

theorem cirMovingRankFluxCost_nonneg : 0 ≤ cirMovingRankFluxCost hν hr heavy := by
  unfold cirMovingRankFluxCost cirRankProfileCost
  positivity

theorem norm_cirMovingRankFlux_sub_le (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ rate/4) :
    ‖cirMovingRankFlux hν hr j heavy b hb hb' - (T).comp Q‖ ≤
      b * cirMovingRankFluxCost hν hr heavy := by
  have hs := norm_cirMovingRankSection_sub_le hν hr j heavy hb'
    (show (0:ℝ) ≤ rate/4 by positivity)
  have hp := norm_cirMovingRankObservation_sub_le hν hr j heavy b 0 hb le_rfl
  rw [cirMovingRankSection_zero,sub_zero,abs_of_nonneg hb] at hs
  rw [cirMovingRankObservation_zero,sub_zero,abs_of_nonneg hb] at hp
  exact norm_rank_difference _ T _ Q hs
    (show ‖T‖ ≤ Real.sqrt (1+(ν+1)/rate) from norm_cirRankOneFactorLift_uniform_le hν hr j heavy false)
    (norm_cirMovingRankObservation_le hν hr j heavy b hb) hp

/-- Pointwise realization. In particular the inner integral is taken
against the original probability, also at the heavy level. -/
theorem cirMovingRankFlux_ae (i : ℤ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ rate/4)
    (v : Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) heavy)) :
    cirMovingRankFlux hν hr (i : ℝ) heavy b hb hb' v =ᵐ[cirEnergyMeasure ν rate (i : ℝ) heavy]
      fun z => (∫ y, (Real.exp (-b*y/2)*Real.sqrt (rate*y/ν))*v (z.1,y) ∂γ) *
        (Real.exp (b*z.2/2)*Real.sqrt (rate*z.2/ν)) := by
  let f := cirMovingRankObservation hν hr (i : ℝ) heavy b hb v
  have ho := cirPivotFactorPairing_ae hν hr heavy i
    (memLp_cirMovingRankProfile_light q hr (-b) (by linarith)) v
  refine (cirMovingRankSection_ae hν hr (i : ℝ) heavy b (by linarith) f).trans ?_
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure q hr
  let σ (y : ℝ) := if heavy then 1+y else 1
  let _ : IsLocallyFiniteMeasure ((γ).withDensity (fun y => ENNReal.ofReal (σ y))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (show Continuous σ by cases heavy <;> simp [σ] <;> fun_prop)
  exact (Measure.quasiMeasurePreserving_fst.ae_eq_comp ho).mono fun z hz =>
    congrArg (· * cirMovingRankProfile ν rate b z.2) hz

end DufetelleMath.MathematicalFinance
