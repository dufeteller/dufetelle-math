/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets

/-! Exact weights of the two affine rank-one lifts in the heavy pivot. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The direct and inverse square-root lifts have explicit quadratic
moments in the heavy gamma pivot. -/
theorem cirHeavyRankFactorMoments {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (inverse : Bool) :
    let γ := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (1+y))
    let p (y : ℝ) := if inverse then (Real.sqrt (rate*y/ν))⁻¹ else Real.sqrt (rate*y/ν)
    (∫ y, (p y)^2 ∂γ) =
      if inverse then ν/(ν-1)+ν/rate else 1+(ν+1)/rate := by
  intro γ p
  let τ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure τ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : NullSingletonClass τ := by unfold τ gammaMeasure; infer_instance
  have hpos : ∀ᵐ y ∂τ, 0 < m y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, τ.ae_ne (0 : ℝ)] with y hy hn
    exact div_pos (mul_pos hr (lt_of_le_of_ne hy hn.symm)) hν₀
  obtain ⟨hm, hm₂, hi⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  change (∫ y, m y ∂τ) = 1 at hm
  change (∫ y, (m y)^2 ∂τ) = 1+1/ν at hm₂
  change (∫ y, (m y)⁻¹ ∂τ) = ν/(ν-1) at hi
  have im : Integrable m τ := by
    by_contra h
    rw [integral_undef h] at hm
    norm_num at hm
  have im₂ : Integrable (fun y => (m y)^2) τ := by
    by_contra h
    rw [integral_undef h] at hm₂
    exact (show 0 < 1+1/ν by positivity).ne' hm₂.symm
  have ii : Integrable (fun y => (m y)⁻¹) τ := by
    by_contra h
    rw [integral_undef h] at hi
    exact (div_pos hν₀ (sub_pos.mpr hν)).ne' hi.symm
  have hDen : Measurable (fun y : ℝ => ENNReal.ofReal (1+y)) := by fun_prop
  change (∫ y, (p y)^2 ∂τ.withDensity (fun y => ENNReal.ofReal (1+y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hDen (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hWeight : (fun y => (ENNReal.ofReal (1+y)).toReal • (p y)^2)
      =ᵐ[τ] fun y => (1+y)*(p y)^2 := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [integral_congr_ae hWeight]
  have hyEq (y : ℝ) : y = (ν/rate)*m y := by dsimp [m]; field_simp
  cases inverse
  · have hF : (fun y => (1+y)*(p y)^2) =ᵐ[τ] fun y => m y+(ν/rate)*(m y)^2 := by
      filter_upwards [hpos] with y hy
      simp only [p, Bool.false_eq_true, ↓reduceIte]
      change (1+y)*(Real.sqrt (m y))^2 = _
      rw [Real.sq_sqrt hy.le]
      calc
        _ = (1+(ν/rate)*m y)*m y := congrArg (fun w => (1+w)*m y) (hyEq y)
        _ = _ := by ring
    rw [integral_congr_ae hF]
    have hAdd := integral_add im (im₂.const_mul (ν/rate))
    rw [hAdd, hm, integral_const_mul, hm₂]
    norm_num
    field_simp
  · have hF : (fun y => (1+y)*(p y)^2) =ᵐ[τ] fun y => (m y)⁻¹+ν/rate := by
      filter_upwards [hpos] with y hy
      simp only [p, ↓reduceIte, inv_pow]
      change (1+y)*((Real.sqrt (m y))^2)⁻¹ = _
      rw [Real.sq_sqrt hy.le]
      calc
        _ = (1+(ν/rate)*m y)*(m y)⁻¹ := congrArg (fun w => (1+w)*(m y)⁻¹) (hyEq y)
        _ = _ := by field_simp [hy.ne', hr.ne']
    rw [integral_congr_ae hF, integral_add ii (integrable_const (ν/rate)), hi, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    rfl


/-- The heavy tensor lift is bounded on the price moment by the exact
quadratic factor-moment constant. -/
theorem cirRankOneFactorLift_heavy_norm_le {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (inverse : Bool)
    (u : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    ‖cirRankOneFactorLift hν hr j true inverse u‖ ≤
      Real.sqrt (if inverse then ν/(ν-1)+ν/rate else 1+(ν+1)/rate)*‖u‖ := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let τ := γ.withDensity (fun y => ENNReal.ofReal (1+y))
  let p (y : ℝ) := if inverse then (Real.sqrt (rate*y/ν))⁻¹ else Real.sqrt (rate*y/ν)
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure τ := IsLocallyFiniteMeasure.withDensity_ofReal
    (by fun_prop : Continuous (fun y : ℝ => 1+y))
  have hp : MemLp p 2 τ := by
    cases inverse
    · exact (cirRankOneFactorProfiles_memLp hν hr true).1
    · exact (cirRankOneFactorProfiles_memLp hν hr true).2
  have hpNorm : ‖hp.toLp p‖ = Real.sqrt
      (if inverse then ν/(ν-1)+ν/rate else 1+(ν+1)/rate) := by
    rw [← cirHeavyRankFactorMoments hν hr inverse, ← Real.sqrt_sq (norm_nonneg (hp.toLp p))]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with y hy
    rw [hy, Real.inner_apply, ← sq]
  have hL := (productL2TensorRight w hp).le_opNorm u
  exact hL.trans (mul_le_mul_of_nonneg_right
    ((norm_productL2TensorRight_le w hp).trans_eq hpNorm) (norm_nonneg _))


end DufetelleMath.MathematicalFinance
