/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy
import DufetelleMath.MathematicalFinance.CIRNormalizedGammaMoments

/-! Exact gamma profile moments for the scalar calibration coordinates. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The factor-marginal profile and its matched horizontal profile have
squared gamma norms `1` and `ν/(ν-1)`. -/
theorem cirRelativeMarginalScalarMomentProfiles {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    let γ := gammaMeasure ν rate
    let ψ (_ : ℝ) := (1 : ℝ)
    let ψx (y : ℝ) := (Real.sqrt (rate*y/ν))⁻¹
    MemLp ψ 2 γ ∧ MemLp ψx 2 γ ∧
      (∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) ∧
      (∫ y, (ψ y)^2 ∂γ) = 1 ∧ (∫ y, (ψx y)^2 ∂γ) = ν/(ν-1) := by
  intro γ ψ ψx
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let _ : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
  have hy : ∀ᵐ y ∂γ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hn
    exact lt_of_le_of_ne hy hn.symm
  have hs : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y := hy.mono fun y hy' =>
    inv_mul_cancel₀ (Real.sqrt_pos.2 (div_pos (mul_pos hr hy') hν₀)).ne'
  have normP : (∫ y, (ψ y)^2 ∂γ) = 1 := by simp [ψ]
  have hInv := (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).2.2
  have normD : (∫ y, (ψx y)^2 ∂γ) = ν/(ν-1) :=
    (integral_congr_ae (hy.mono fun y hy' => by
      change ((Real.sqrt (rate*y/ν))⁻¹)^2 = (rate*y/ν)⁻¹
      rw [inv_pow,Real.sq_sqrt (div_pos (mul_pos hr hy') hν₀).le])).trans hInv
  exact ⟨memLp_const 1,cirGammaInverseSqrt_memLp hν hr,hs,normP,normD⟩

/-- The normalized-factor profile and its matching horizontal profile
have squared gamma norms `1+1/ν` and `1`. -/
theorem cirRelativeFactorScalarMomentProfiles {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    let γ := gammaMeasure ν rate
    let ψ (y : ℝ) := rate*y/ν
    let ψx (y : ℝ) := Real.sqrt (rate*y/ν)
    MemLp ψ 2 γ ∧ MemLp ψx 2 γ ∧
      (∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) ∧
      (∫ y, (ψ y)^2 ∂γ) = 1+1/ν ∧ (∫ y, (ψx y)^2 ∂γ) = 1 := by
  intro γ ψ ψx
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  have he : ∀ᵐ y ∂γ, (ψx y)^2 = ψ y := (ae_nonneg_gammaMeasure ν rate).mono fun y hy =>
    Real.sq_sqrt (div_nonneg (mul_nonneg hr.le hy) hν₀.le)
  have hn := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  refine ⟨(cirGammaFactorMoment_memLp hν hr).1,(cirGammaFactorMoment_memLp hν hr).2,?_,hn.2.1,?_⟩
  · exact he.mono fun y hy => (pow_two (ψx y)).symm.trans hy
  · exact (integral_congr_ae he).trans hn.1

end DufetelleMath.MathematicalFinance
