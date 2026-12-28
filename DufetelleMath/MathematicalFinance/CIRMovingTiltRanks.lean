/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltMoments

/-! The two rank corrections under the inverse tilt. The observation
uses the original gamma law for both target weights. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

private theorem damp_mul_profile (ν rate α y g : ℝ) :
    Real.exp ((-α/2)*y) * (g * cirMovingRankProfile ν rate α y) =
      Real.sqrt (rate*y/ν) * g := by
  have he : Real.exp ((-α/2)*y) * Real.exp (α*y/2) = 1 := by
    rw [← Real.exp_add,show -α/2*y+α*y/2 = 0 by ring,Real.exp_zero]
  unfold cirMovingRankProfile
  calc
    _ = (Real.exp ((-α/2)*y) * Real.exp (α*y/2)) * (Real.sqrt (rate*y/ν)*g) := by ring
    _ = _ := by rw [he,one_mul]

private theorem damp_mul_affine {ν rate y : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (hy : 0 < y) (α g b c : ℝ) :
    Real.exp ((-α/2)*y) * ((ν/2*c)*(g * cirMovingInverseRankProfile ν rate α y) +
      (b-ν/2*c)*(g * cirMovingRankProfile ν rate α y)) =
    (b*(rate*y/ν)+c*(ν-rate*y)/2)*g/Real.sqrt (rate*y/ν) := by
  have hn := zero_lt_one.trans hν
  have hm : 0 < rate*y/ν := by positivity
  have hs := Real.sqrt_pos.mpr hm
  have he : Real.exp ((-α/2)*y) * (g * cirMovingInverseRankProfile ν rate α y) =
      g * (Real.sqrt (rate*y/ν))⁻¹ := by
    unfold cirMovingInverseRankProfile
    rw [mul_left_comm g,← mul_assoc,← Real.exp_add,show -α/2*y+α*y/2 = 0 by ring,
      Real.exp_zero,one_mul]
  rw [mul_add,mul_left_comm _ (ν/2*c),he,mul_left_comm _ (b-ν/2*c),damp_mul_profile]
  apply (eq_div_iff hs.ne').mpr
  rw [add_mul,mul_assoc (ν/2*c),mul_assoc g,inv_mul_cancel₀ hs.ne',mul_one,
    mul_assoc (b-ν/2*c),mul_right_comm _ g,← pow_two,Real.sq_sqrt hm.le]
  field_simp
  ring

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)
  (α : ℝ) (ha : 0 ≤ α)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) heavy α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j : ℝ) heavy α ha
local notation "γ" => gammaMeasure ν rate
local notation "Q" => cirMovingRankObservation hν hr (j : ℝ) heavy α ha
local notation "P" => cirMovingStateMoment hν hr (j : ℝ) heavy α ha
local notation "p" => (cirGammaFactorMoment_memLp hν hr).1
local notation "q" => (cirGammaFactorMoment_memLp hν hr).2

variable {B : ℝ} (d : CIRMovingDriftAt B) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

theorem cirMovingRankFlux_inverseTilt_ae (u : V) :
    D (cirMovingRankFlux hν hr (j : ℝ) heavy α ha hb (X u)) =ᵐ[μ] fun z =>
      Real.sqrt (rate*z.2/ν) * cirClosedEnergyFactorMoment hν hr (j : ℝ) heavy q 1 (T u) z.1 := by
  have hh : α < rate := by linarith
  let L := cirMovingRankSection hν hr (j : ℝ) heavy α hh
  rw [← cirMovingRankObservation_horizontal hν hr j heavy α ha u]
  filter_upwards [cirPivotInverseTilt_ae hν (j : ℝ) heavy α ha (L (Q (X u))),
    cirMovingRankSection_ae hν hr (j : ℝ) heavy α hh (Q (X u))] with z hd hl
  change D (L (Q (X u))) z = _
  change L (Q (X u)) z = _ at hl
  rw [hd,hl]
  exact damp_mul_profile _ _ _ _ _

theorem cirMovingStateRank_inverseTilt_ae (u : V) :
    D (cirMovingStateRank hν hr (j : ℝ) heavy d α ha hb heavy (S u)) =ᵐ[μ] fun z =>
      (d.D z.1*(rate*z.2/ν)+d.c z.1*(ν-rate*z.2)/2)*
        cirClosedEnergyFactorMoment hν hr (j : ℝ) heavy p 0 (T u) z.1/Real.sqrt (rate*z.2/ν) := by
  let L := cirMovingStateRankLift hν hr (j : ℝ) heavy d α hb
  rw [← cirMovingStateMoment_inverseTilt hν hr j heavy α ha u]
  filter_upwards [cirPivotInverseTilt_ae hν (j : ℝ) heavy α ha (L (P (S u))),
    cirMovingStateRankLift_ae hν hr (j : ℝ) heavy d α hb (P (S u)),
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν (j : ℝ) heavy] with z hd hl hz
  change D (L (P (S u))) z = _
  change L (P (S u)) z = _ at hl
  rw [hd,hl]
  exact damp_mul_affine hν hr hz _ _ _ _

end DufetelleMath.MathematicalFinance
