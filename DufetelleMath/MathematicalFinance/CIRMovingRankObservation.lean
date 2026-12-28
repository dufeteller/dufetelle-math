/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankProfile
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters
import Foundations.MeasureTheory.FactorPairingProfileIncrement

/-! The original-gamma observation of the price derivative in conjugated
coordinates. The exponential in this profile has the opposite sign from
the one in the tensor section. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "γ" => gammaMeasure ν rate
local notation "F" => cirMovingRankProfile ν rate
local notation "q" => zero_lt_one.trans hν
local notation "M[" b "," h "]" => memLp_cirMovingRankProfile_light q hr b h

/-- Pair with the original gamma law after damping by the half tilt. -/
noncomputable def cirMovingRankObservation (b : ℝ) (hb : 0 ≤ b) : H →L[ℝ] Z :=
  cirPivotFactorPairing hν hr j heavy (M[-b,by linarith])

local notation "P[" b "," h "]" => cirMovingRankObservation hν hr j heavy b h

theorem cirMovingRankObservation_zero :
    P[0,le_rfl] = cirPivotFactorPairing hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 := by
  have he : F (-0) = fun y => Real.sqrt (rate*y/ν) := by
    funext y
    simp [cirMovingRankProfile]
  unfold cirMovingRankObservation
  exact congrArg (fun p : {g : ℝ → ℝ // MemLp g 2 γ} =>
    cirPivotFactorPairing hν hr j heavy p.property)
    (show (⟨F (-0),M[-0,by linarith]⟩ : {g : ℝ → ℝ // MemLp g 2 γ}) =
      ⟨_,(cirGammaFactorMoment_memLp hν hr).2⟩ from Subtype.ext he)

theorem norm_cirMovingRankObservation_le (b : ℝ) (hb : 0 ≤ b) :
    ‖P[b,hb]‖ ≤ 1 := by
  let h := M[-b,by linarith]
  refine (norm_cirPivotFactorPairing_le hν hr j heavy h).trans ?_
  have hi : Integrable (fun y => rate*y/ν) γ := by
    let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure q hr
    exact (cirGammaFactorMoment_memLp hν hr).1.integrable (by norm_num)
  refine Real.sqrt_le_one.mpr (le_trans ?_
    (le_of_eq (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1))
  refine integral_mono_ae h.integrable_sq hi ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  have hp := q
  have hm : 0 ≤ rate*y/ν := by positivity
  have hd : Real.exp (-b*y/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hy) (by norm_num))
  unfold cirMovingRankProfile
  rw [mul_pow,Real.sq_sqrt hm]
  exact mul_le_of_le_one_left hm (pow_le_one₀ (Real.exp_nonneg _) hd)

theorem norm_cirMovingRankObservation_sub_le (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖P[b,hb] - P[c,hc]‖ ≤
      |b-c| * cirRankProfileCost (memLp_cirRankProfileEnvelope_light q hr) := by
  let _ : IsLocallyFiniteMeasure W := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure q hr
  have hμ : (W).prod γ ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  let hb₁ := M[-b,by linarith]
  let hc₁ := M[-c,by linarith]
  let A := productL2FactorPairing W hb₁ - productL2FactorPairing W hc₁
  have hR : ‖R‖ ≤ 1 := by
    simpa [R] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  have he : P[b,hb] - P[c,hc] = A.comp R := by ext1; rfl
  rw [he]
  refine (A.opNorm_comp_le R).trans ((mul_le_of_le_one_right (norm_nonneg A) hR).trans ?_)
  refine (norm_productL2FactorPairing_sub_profile_le W hb₁ hc₁).trans ?_
  have h := norm_cirMovingRankProfile_sub_le (ae_nonneg_gammaMeasure ν rate)
    (memLp_cirRankProfileEnvelope_light q hr) (by linarith) (by linarith) hb₁ hc₁
  rwa [show -b - -c = -(b-c) by ring,abs_neg] at h

end DufetelleMath.MathematicalFinance
