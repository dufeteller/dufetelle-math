/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHorizontalGradient
import DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms

/-! Pairing the price gradient with the inverse square-root of the
normalized factor after conjugation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open private integral_damp_gamma damp from DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "γ" => gammaMeasure ν rate
local notation "D[" α "," h "]" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) heavy α h
local notation "T" => cirRankOneFactorLift hν hr (j : ℝ) heavy false
local notation "P" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaInverseSqrt_memLp hν hr)

/-- The weighted inverse moment on the rank-one section is exactly the
gamma Laplace transform times the original price coordinate. -/
theorem cirMovingRankPair (α : ℝ) (hα : 0 ≤ α) (f : Z) :
    P (D[α,hα] (T f)) = (rate/(rate+α/2))^ν • f := by
  let _ : IsLocallyFiniteMeasure W := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let _ : NullSingletonClass γ := by unfold gammaMeasure; infer_instance
  let m := (rate/(rate+α/2))^ν
  have ha := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (j : ℝ) heavy)
  have he := Measure.ae_ae_of_ae_prod (ha.ae_eq (cirPivotInverseTilt_ae hν (j : ℝ) heavy α hα (T f)))
  have ht := Measure.ae_ae_of_ae_prod (ha.ae_eq (cirRankOneFactorLift_ae hν hr (j : ℝ) heavy false f))
  apply Lp.ext
  filter_upwards [cirPivotFactorPairing_ae hν hr heavy j (cirGammaInverseSqrt_memLp hν hr)
    (D[α,hα] (T f)),he,ht,Lp.coeFn_smul m f] with x hx hd hl hs
  have eq : (fun y => (Real.sqrt (rate*y/ν))⁻¹ * D[α,hα] (T f) (x,y)) =ᵐ[γ]
      fun y => damp α y * f x := by
    filter_upwards [hd,hl,ae_nonneg_gammaMeasure ν rate,(γ).ae_ne (0 : ℝ)] with y hy hl' hn hz
    have hm := (Real.sqrt_pos.mpr
      (div_pos (mul_pos hr (lt_of_le_of_ne hn hz.symm)) (zero_lt_one.trans hν))).ne'
    change D[α,hα] (T f) (x,y) = damp α y * T f (x,y) at hy
    change T f (x,y) = f x * Real.sqrt (rate*y/ν) at hl'
    change (Real.sqrt (rate*y/ν))⁻¹ * D[α,hα] (T f) (x,y) = _
    rw [hy,hl']
    field_simp
  change _ = (m • f) x
  rw [hx,integral_congr_ae eq,integral_mul_const,integral_damp_gamma hν hr α hα,hs,Pi.smul_apply,smul_eq_mul]

theorem norm_cirMovingInversePair_le (α : ℝ) (hα : 0 ≤ α) (v : H) :
    ‖P (D[α,hα] v)‖ ≤ Real.sqrt (ν/(ν-1))*‖v‖ := by
  have ho : ‖P‖ ≤ Real.sqrt (ν/(ν-1)) := by
    refine (norm_cirPivotFactorPairing_le hν hr (j : ℝ) heavy (cirGammaInverseSqrt_memLp hν hr)).trans ?_
    apply Real.sqrt_le_sqrt
    refine le_of_eq (Eq.trans ?_ (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).2.2)
    refine integral_congr_ae ((ae_nonneg_gammaMeasure ν rate).mono fun y hy => ?_)
    change (Real.sqrt (rate*y/ν))⁻¹ ^ 2 = (rate*y/ν)⁻¹
    rw [inv_pow,Real.sq_sqrt (div_nonneg (mul_nonneg hr.le hy) (zero_lt_one.trans hν).le)]
  have hd := (D[α,hα]).le_of_opNorm_le (norm_cirPivotInverseTilt_le hν (j : ℝ) heavy α hα) v
  rw [one_mul] at hd
  exact ((P).le_of_opNorm_le ho _).trans (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))

end DufetelleMath.MathematicalFinance
