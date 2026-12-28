/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankPair

/-! Uniform control of the moving centered price gradient after removal
of a price-dependent rank-one component, at either physical weight. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

/-- A bounded functional vanishing on a vector detects its distance from
a lifted section if the composition has a uniform scalar lower bound. -/
theorem cirRankSection_distance {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : H →L[ℝ] Z) (T : Z →L[ℝ] H) (X : H) (f : Z)
    {A B m δ : ℝ} (hA : ∀ v, ‖P v‖ ≤ A*‖v‖) (hB : ‖T‖ ≤ B)
    (hδ : 0 < δ) (hm : δ ≤ m) (hX : P X = 0) (hf : P (T f) = m • f) :
    ‖X‖ ≤ (1+B*(A/δ))*‖X-T f‖ := by
  have hc := hA (X-T f)
  rw [map_sub,hX,hf,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg (hδ.le.trans hm)] at hc
  have hb : ‖f‖ ≤ A/δ * ‖X-T f‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans hc
  calc
    ‖X‖ ≤ ‖X-T f‖ + ‖T f‖ := norm_le_norm_sub_add X (T f)
    _ ≤ ‖X-T f‖ + B*(A/δ*‖X-T f‖) := add_le_add le_rfl
      ((T.le_of_opNorm_le hB f).trans <| mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans hB))
    _ = _ := by ring

noncomputable def cirMovingGradientConstant (ν rate : ℝ) :=
  1+Real.sqrt (1+(ν+1)/rate)*(Real.sqrt (ν/(ν-1))/(2/3:ℝ)^ν)

theorem cirMovingGradientConstant_pos (ν rate : ℝ) : 0 < cirMovingGradientConstant ν rate := by
  unfold cirMovingGradientConstant
  positivity

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "D[" α "," h "]" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) heavy α h
local notation "T" => cirRankOneFactorLift hν hr (j : ℝ) heavy false
local notation "P" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaInverseSqrt_memLp hν hr)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

/-- The original gamma centering controls the horizontal component in the
fixed graph throughout the moving strip. No price derivative of the tilt
and no smallness of the market surface are used here. -/
theorem cirMovingCenteredHorizontal_coercivity (α : ℝ) (hα : 0 ≤ α) (ha : α ≤ rate/4)
    (u : V) (hu : cirMovingCenteredObservation hν hr (j : ℝ) heavy α hα u = 0) (f : Z) :
    ‖X u‖ ≤ cirMovingGradientConstant ν rate * ‖X u - T f‖ := by
  have hm : (2/3:ℝ)^ν ≤ (rate/(rate+α/2))^ν := by
    refine Real.rpow_le_rpow (by norm_num) ?_ (zero_lt_one.trans hν).le
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact cirRankSection_distance ((P).comp D[α,hα]) T (X u) f
    (norm_cirMovingInversePair_le hν hr j heavy α hα)
    (show ‖T‖ ≤ Real.sqrt (1+(ν+1)/rate) from norm_cirRankOneFactorLift_uniform_le hν hr (j : ℝ) heavy false)
    (by positivity) hm (cirMovingCentered_inverseMoment_eq_zero hν hr (j : ℝ) heavy α hα u hu)
    (cirMovingRankPair hν hr j heavy α hα f)

end DufetelleMath.MathematicalFinance
