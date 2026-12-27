/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorFibreRestriction
import DufetelleMath.MathematicalFinance.CIRHeavyRankMoments

/-! The fixed square-root factor for the sources independent of the energy state. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ[" b "]" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if b then 1+y else 1))
local notation "ν₀" => zero_lt_one.trans hν

include hν hr in
private theorem normalizedRoot_eq (y : ℝ) :
    Real.sqrt (ν/rate) * Real.sqrt (rate*y/ν) = Real.sqrt y := by
  rw [← Real.sqrt_mul (div_nonneg (ν₀).le hr.le),
    show ν/rate*(rate*y/ν) = y by field_simp [hr.ne',(ν₀).ne']]

include hν hr in
private theorem squareRootFibre_memLp (heavy : Bool) : MemLp Real.sqrt 2 γ[heavy] := by
  apply ((cirRankOneFactorProfiles_memLp hν hr heavy).1.const_mul (Real.sqrt (ν/rate))).ae_eq
  exact ae_of_all _ (normalizedRoot_eq hν hr)

/-- The price-independent square root of the CIR factor at either gamma weight. -/
noncomputable def cirSquareRootGammaFibre (heavy : Bool) : Lp ℝ 2 γ[heavy] :=
  (squareRootFibre_memLp hν hr heavy).toLp Real.sqrt

theorem cirSquareRootGammaFibre_ae (heavy : Bool) :
    cirSquareRootGammaFibre hν hr heavy =ᵐ[γ[heavy]] Real.sqrt :=
  (squareRootFibre_memLp hν hr heavy).coeFn_toLp

/-- The factor remains the same physical field under heavy-to-light restriction. -/
theorem cirFactorFibreRestrictHeavy_squareRoot :
    cirFactorFibreRestrictHeavy ν rate (cirSquareRootGammaFibre hν hr true) =
      cirSquareRootGammaFibre hν hr false := by
  have hac : γ[false] ≪ γ[true] := by
    apply Measure.absolutelyContinuous_of_le
    apply withDensity_mono
    filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hy)
  exact Lp.ext ((cirFactorFibreRestrictHeavy_ae ν rate _).trans
    ((hac.ae_eq (cirSquareRootGammaFibre_ae hν hr true)).trans
      (cirSquareRootGammaFibre_ae hν hr false).symm))

include hν hr in
private theorem normalizedRoot_moment (heavy : Bool) :
    (∫ y, (Real.sqrt (rate*y/ν))^2 ∂γ[heavy]) =
      if heavy then 1+(ν+1)/rate else 1 := by
  cases heavy
  · have he : γ[false] = gammaMeasure ν rate := by
      change (gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal 1) = _
      rw [ENNReal.ofReal_one,show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl,withDensity_one]
    rw [he]
    exact (integral_congr_ae ((ae_nonneg_gammaMeasure ν rate).mono fun y hy =>
      Real.sq_sqrt (div_nonneg (mul_nonneg hr.le hy) (ν₀).le))).trans
        (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  · exact cirHeavyRankFactorMoments hν hr false

/-- Exact factor norm, with the additional second gamma moment at the heavy weight. -/
theorem norm_cirSquareRootGammaFibre (heavy : Bool) :
    ‖cirSquareRootGammaFibre hν hr heavy‖ =
      Real.sqrt ((ν/rate) * (if heavy then 1+(ν+1)/rate else 1)) := by
  let u := cirSquareRootGammaFibre hν hr heavy
  have h : ‖u‖^2 = (ν/rate) * (if heavy then 1+(ν+1)/rate else 1) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← normalizedRoot_moment hν hr heavy,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [cirSquareRootGammaFibre_ae hν hr heavy] with y hy
    change ⟪cirSquareRootGammaFibre hν hr heavy y,cirSquareRootGammaFibre hν hr heavy y⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq,hy,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← normalizedRoot_eq hν hr y,mul_pow,Real.sq_sqrt (div_nonneg (ν₀).le hr.le)]
  exact (Real.sqrt_sq (norm_nonneg u)).symm.trans (congrArg Real.sqrt h)

end DufetelleMath.MathematicalFinance
