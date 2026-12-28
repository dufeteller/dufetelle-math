/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingInverseRankProfile
import DufetelleMath.MathematicalFinance.CIRMovingRankSection

/-! The inverse-root and direct-root sections of lower-order moment
currents with uniform bounds on the full moving strip. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory
open private finite_section_weight finite_section_factor from
  DufetelleMath.MathematicalFinance.CIRMovingRankSection

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "I" => cirMovingInverseRankProfile ν rate
local notation "M[" b "," h "]" => memLp_cirMovingInverseRankProfile hν hr heavy b h

noncomputable def cirMovingInverseRankSection (b : ℝ) (hb : b ≤ rate/4) : Z →L[ℝ] H := by
  let _ := finite_section_weight j
  let _ := finite_section_factor hν hr heavy
  exact productL2TensorRight W (M[b,hb])

local notation "L[" b "," h "]" => cirMovingInverseRankSection hν hr j heavy b h

theorem cirMovingInverseRankSection_ae (b : ℝ) (hb : b ≤ rate/4) (f : Z) :
    L[b,hb] f =ᵐ[μ] fun z => f z.1 * I b z.2 := by
  let _ := finite_section_weight j
  let _ := finite_section_factor hν hr heavy
  exact productL2TensorRight_ae W (M[b,hb]) f

theorem cirMovingInverseRankSection_zero :
    L[0,by positivity] = cirRankOneFactorLift hν hr j heavy true := by
  ext1 f
  apply Lp.ext
  filter_upwards [cirMovingInverseRankSection_ae hν hr j heavy 0 (by positivity) f,
    cirRankOneFactorLift_ae hν hr j heavy true f] with z h h'
  rw [h,h']
  simp [cirMovingInverseRankProfile]

theorem norm_cirMovingInverseRankSection_sub_le {b c : ℝ} (hb : b ≤ rate/4) (hc : c ≤ rate/4) :
    ‖L[b,hb] - L[c,hc]‖ ≤ |b-c| * cirInverseRankProfileCost hν hr heavy := by
  let _ := finite_section_weight j
  let _ := finite_section_factor hν hr heavy
  exact (norm_cirFactorSection_sub_le j heavy (M[b,hb]) (M[c,hc])).trans
    (norm_cirMovingInverseRankProfile_sub_le hν hr heavy hb hc)

noncomputable def cirMovingRankSectionBound (inverse : Bool) :=
  Real.sqrt (if inverse then ν/(ν-1)+ν/rate else 1+(ν+1)/rate) + rate/4 *
    (if inverse then cirInverseRankProfileCost hν hr heavy else
      cirRankProfileCost (memLp_cirRankProfileEnvelope (zero_lt_one.trans hν) hr heavy))

theorem cirMovingRankSectionBound_nonneg (inverse : Bool) :
    0 ≤ cirMovingRankSectionBound hν hr heavy inverse := by
  have hp := zero_lt_one.trans hν
  unfold cirMovingRankSectionBound
  cases inverse <;> simp only [Bool.false_eq_true,↓reduceIte,cirInverseRankProfileCost,cirRankProfileCost]
    <;> positivity

/-- Neither price center nor tilt enters the common section bounds. -/
theorem norm_cirMovingRankSections_le (b : ℝ) (h₀ : 0 ≤ b) (hb : b ≤ rate/4) :
    ‖L[b,hb]‖ ≤ cirMovingRankSectionBound hν hr heavy true ∧
    ‖cirMovingRankSection hν hr j heavy b (by linarith)‖ ≤
      cirMovingRankSectionBound hν hr heavy false := by
  have hi := norm_cirMovingInverseRankSection_sub_le hν hr j heavy hb
    (show 0 ≤ rate/4 by positivity)
  have hd := norm_cirMovingRankSection_sub_le hν hr j heavy hb
    (show 0 ≤ rate/4 by positivity)
  rw [cirMovingInverseRankSection_zero,sub_zero,abs_of_nonneg h₀] at hi
  rw [cirMovingRankSection_zero,sub_zero,abs_of_nonneg h₀] at hd
  have hp := zero_lt_one.trans hν
  constructor
  · refine (norm_le_norm_sub_add _ (cirRankOneFactorLift hν hr j heavy true)).trans ?_
    rw [add_comm]
    exact add_le_add (norm_cirRankOneFactorLift_uniform_le hν hr j heavy true)
      (hi.trans (mul_le_mul_of_nonneg_right hb (by unfold cirInverseRankProfileCost; positivity)))
  · refine (norm_le_norm_sub_add _ (cirRankOneFactorLift hν hr j heavy false)).trans ?_
    rw [add_comm]
    exact add_le_add (norm_cirRankOneFactorLift_uniform_le hν hr j heavy false)
      (hd.trans (mul_le_mul_of_nonneg_right hb (by unfold cirRankProfileCost; positivity)))

end DufetelleMath.MathematicalFinance
