/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLowerFluxBudgets

/-! The affine rank-one current as a sum of its two gamma moment lifts. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The two bounded moment lifts realize the exact affine rank-one
horizontal current after dividing by the normalized square-root weight. -/
theorem cirLightAffineRankCurrent_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (D c : ℝ → ℝ) (hD : Continuous D) (hc : Continuous c)
    {D₀ c₀ : ℝ} (hDb : ∀ x, |D x| ≤ D₀) (hcb : ∀ x, |c x| ≤ c₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let μ := cirEnergyMeasure ν rate j false
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    let p (z : ℝ × ℝ) := (ν/2)*c z.1
    let q (z : ℝ × ℝ) := D z.1-p z
    let hp : AEStronglyMeasurable p μ :=
      (continuous_const.mul (hc.comp continuous_fst)).aestronglyMeasurable
    let hq : AEStronglyMeasurable q μ :=
      ((hD.comp continuous_fst).sub (continuous_const.mul (hc.comp continuous_fst))).aestronglyMeasurable
    let hpB : ∀ᵐ z ∂μ, ‖p z‖ ≤ (ν/2)*c₀ :=
      ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ν/2)]
        exact mul_le_mul_of_nonneg_left (hcb z.1) (by linarith)
    let hqB : ∀ᵐ z ∂μ, ‖q z‖ ≤ D₀+(ν/2)*c₀ :=
      ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hDb z.1) (by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ν/2)]
          exact mul_le_mul_of_nonneg_left (hcb z.1) (by linarith)))
    let K := boundedRealLpMultiplier hp hpB (cirRankOneFactorLift hν hr j false true k) +
      boundedRealLpMultiplier hq hqB (cirRankOneFactorLift hν hr j false false k)
    K =ᵐ[μ] fun z => (D z.1*(rate*z.2/ν)+c z.1*(ν-rate*z.2)/2)*k z.1/Real.sqrt (rate*z.2/ν) := by
  intro μ k p q hp hq hpB hqB K
  let I := cirRankOneFactorLift hν hr j false true k
  let A := cirRankOneFactorLift hν hr j false false k
  filter_upwards [Lp.coeFn_add (boundedRealLpMultiplier hp hpB I)
    (boundedRealLpMultiplier hq hqB A), boundedRealLpMultiplier_ae hp hpB I,
    boundedRealLpMultiplier_ae hq hqB A, cirRankOneFactorLift_ae hν hr j false true k,
    cirRankOneFactorLift_ae hν hr j false false k,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hK hI hA hi ha hz
  change I z = k z.1*(Real.sqrt (rate*z.2/ν))⁻¹ at hi
  change A z = k z.1*Real.sqrt (rate*z.2/ν) at ha
  rw [hK, Pi.add_apply, hI, hA, hi, ha]
  dsimp only [p, q]
  have hm : 0 < rate*z.2/ν := div_pos (mul_pos hr hz) (by linarith)
  have hν₀ : ν ≠ 0 := by linarith
  have hsq := Real.sq_sqrt hm.le
  have hs := (Real.sqrt_pos.2 hm).ne'
  field_simp [hs, hν₀]
  ring_nf
  simp only [div_eq_mul_inv] at hsq
  rw [hsq]
  field_simp [hν₀]
  ring

end DufetelleMath.MathematicalFinance
