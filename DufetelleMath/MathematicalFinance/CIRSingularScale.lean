/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Scale density at the lower boundary of a CIR with singular share drift. -/

open Filter MeasureTheory Set
open scoped Topology Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Scale density extended by zero at the absorbing boundary. -/
noncomputable def singularCIRScaleDensity (ν α c β y : ℝ) : ℝ :=
  if 0 < y then y^(-ν)*Real.exp (α*y-c*y^(-β)) else 0

/-- The factor in the derivative of the rescaled density has a finite
positive limit at zero when the drift is singular. -/
theorem hasDerivAt_rescaled_singularCIRScaleDensity
    (ν α c β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => z^(β+1)*singularCIRScaleDensity ν α c β z)
      (singularCIRScaleDensity ν α c β y*(c*β+(β+1-ν)*y^β+α*y^(β+1))) y := by
  let f := fun z : ℝ => α*z-c*z^(-β)
  have he : HasDerivAt f (α+c*β*y^(-β-1)) y := by
    have h := ((hasDerivAt_id y).const_mul α).sub
      ((Real.hasDerivAt_rpow_const (p := -β) (Or.inl hy.ne')).const_mul c)
    convert h using 1
    · rfl
    · ring
  have hPow (p : ℝ) : HasDerivAt (fun z : ℝ => z^p) (p*y^(p-1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hh := (hPow (β+1-ν)).mul he.exp
  have hPos : ∀ᶠ z : ℝ in 𝓝 y, 0 < z := Ioi_mem_nhds hy
  have hEq : (fun z => z^(β+1-ν)*Real.exp (f z)) =ᶠ[𝓝 y]
      fun z => z^(β+1)*singularCIRScaleDensity ν α c β z := by
    filter_upwards [hPos] with z hz
    rw [singularCIRScaleDensity,ite_eq_left hz]
    dsimp only [f]
    rw [← mul_assoc,← Real.rpow_add hz,sub_eq_add_neg]
  refine (hh.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  rw [singularCIRScaleDensity,ite_eq_left hy]
  have h1 : y^(β+1-ν) = y^(-ν)*y^(β+1) := by rw [← Real.rpow_add hy]; congr 1; ring
  have h2 : y^(β+1-ν-1) = y^(-ν)*y^β := by rw [← Real.rpow_add hy]; congr 1; ring
  have h3 : y^(β+1)*y^(-β-1) = 1 := by rw [← Real.rpow_add hy]; simp
  rw [h1,h2]
  dsimp only [f]
  linear_combination y^(-ν)*Real.exp (α*y-c*y^(-β))*c*β*h3

/-- Exponential damping dominates every algebraic singularity in the
scale density at the lower endpoint. -/
theorem tendsto_singularCIRScaleDensity_zero {ν α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (singularCIRScaleDensity ν α c β) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν/β) c hc).comp
    (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hβ))
  have hExp : Tendsto (fun y : ℝ => Real.exp (α*y)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hc' : Continuous (fun y : ℝ => Real.exp (α*y)) := by fun_prop
    simpa only [mul_zero,Real.exp_zero] using
      (hc'.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h := hh.mul hExp
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy₀ : 0 < y := hy
  rw [singularCIRScaleDensity,ite_eq_left hy₀]
  change ((y^(-β))^(ν/β)*Real.exp (-c*y^(-β)))*Real.exp (α*y) = _
  rw [← Real.rpow_mul hy₀.le,show -β*(ν/β) = -ν by field_simp [hβ.ne'],
    mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- The extension by zero makes the singular scale density continuous,
including at the lower endpoint. -/
theorem continuous_singularCIRScaleDensity {ν α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Continuous (singularCIRScaleDensity ν α c β) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hh : singularCIRScaleDensity ν α c β =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z (hz : z < 0)
      simp only [singularCIRScaleDensity,ite_eq_right (not_lt.mpr hz.le)]
    exact continuousAt_const.congr hh.symm
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hEq : singularCIRScaleDensity ν α c β =ᶠ[𝓝[<] (0:ℝ)] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
        simp only [singularCIRScaleDensity,ite_eq_right (not_lt.mpr hz.le)]
      unfold ContinuousWithinAt
      rw [show singularCIRScaleDensity ν α c β 0 = 0 by simp [singularCIRScaleDensity] ]
      exact tendsto_const_nhds.congr' hEq.symm
    · unfold ContinuousWithinAt
      rw [show singularCIRScaleDensity ν α c β 0 = 0 by simp [singularCIRScaleDensity] ]
      exact tendsto_singularCIRScaleDensity_zero hc hβ
  · have hh : singularCIRScaleDensity ν α c β =ᶠ[𝓝 y]
        fun z => z^(-ν)*Real.exp (α*z-c*z^(-β)) := by
      filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
      simp only [singularCIRScaleDensity,ite_eq_left hz]
    have hCont : ContinuousAt (fun z : ℝ => z^(-ν)*Real.exp (α*z-c*z^(-β))) y := by
      apply ContinuousAt.mul
      · exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).continuousAt
      · have hInner : ContinuousAt (fun z : ℝ => α*z-c*z^(-β)) y :=
          (continuousAt_id.const_mul α).sub
            ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).continuousAt.const_mul c)
        exact Real.continuous_exp.continuousAt.comp hInner
    exact hCont.congr hh.symm

/-- L'Hôpital gives the exact lower-boundary ratio of scale to scale
density divided by the power used in Feller's test. -/
theorem tendsto_singularCIRScale_ratio {ν α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun y => (∫ z in (0:ℝ)..y, singularCIRScaleDensity ν α c β z)/
      (y^(β+1)*singularCIRScaleDensity ν α c β y)) (𝓝[>] (0:ℝ)) (𝓝 ((c*β)⁻¹)) := by
  let S := singularCIRScaleDensity ν α c β
  let k := fun y : ℝ => c*β+(β+1-ν)*y^β+α*y^(β+1)
  have hS : Continuous S := continuous_singularCIRScaleDensity hc hβ
  have hPow (q : ℝ) (hq : 0 < q) :
      Tendsto (fun y : ℝ => y^q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hC : ContinuousAt (fun y : ℝ => y^q) 0 :=
      Real.continuousAt_rpow_const 0 q (Or.inr hq.le)
    simpa only [Real.zero_rpow hq.ne'] using hC.tendsto.mono_left nhdsWithin_le_nhds
  have hκ : Tendsto k (𝓝[>] (0:ℝ)) (𝓝 (c*β)) := by
    have hConst : Tendsto (fun _ : ℝ => c*β) (𝓝[>] (0:ℝ)) (𝓝 (c*β)) := tendsto_const_nhds
    have h := (hConst.add ((hPow β hβ).const_mul (β+1-ν))).add
      ((hPow (β+1) (by linarith)).const_mul α)
    simpa only [mul_zero,add_zero] using h
  have hκPos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < k y := hκ (Ioi_mem_nhds (mul_pos hc hβ))
  have hD₁ : ∀ᶠ y : ℝ in 𝓝[>] 0, HasDerivAt (fun x => ∫ z in (0:ℝ)..x, S z) (S y) y :=
    Eventually.of_forall fun y => (hS.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hD₂ : ∀ᶠ y : ℝ in 𝓝[>] 0, HasDerivAt (fun x : ℝ => x^(β+1)*S x) (S y*k y) y := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact hasDerivAt_rescaled_singularCIRScaleDensity ν α c β hy
  have hS₀ (y : ℝ) (hy : 0 < y) : 0 < S y := by
    simp only [S,singularCIRScaleDensity,ite_eq_left hy]
    positivity
  have hNZ : ∀ᶠ y : ℝ in 𝓝[>] 0, S y*k y ≠ 0 := by
    filter_upwards [hκPos,self_mem_nhdsWithin] with y hk (hy : 0 < y)
    exact (mul_pos (hS₀ y hy) hk).ne'
  have hN : Tendsto (fun x => ∫ z in (0:ℝ)..x, S z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (hS.integral_hasStrictDerivAt 0 0).hasDerivAt.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [intervalIntegral.integral_same] using h
  have hSRight : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_singularCIRScaleDensity_zero hc hβ
  have hD : Tendsto (fun x : ℝ => x^(β+1)*S x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (hPow (β+1) (by linarith)).mul hSRight
  have hRatio : Tendsto (fun x => S x/(S x*k x)) (𝓝[>] (0:ℝ)) (𝓝 ((c*β)⁻¹)) := by
    refine (hκ.inv₀ (mul_pos hc hβ).ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [← one_div,mul_comm (S x)]
    simpa only [one_mul] using (mul_div_mul_right 1 (k x) (hS₀ x hx).ne').symm
  exact HasDerivAt.lhopital_zero_nhdsGT hD₁ hD₂ hNZ hN hD hRatio

/-- The nonconstant part of the lower Feller integrand is integrable
on every bounded interval from zero. The speed factor is a constant
multiple of the reciprocal of the factor level and the scale density. -/
theorem singularCIRScale_boundary_integrable {ν α c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun y : ℝ => (∫ z in (0:ℝ)..y, singularCIRScaleDensity ν α c β z)/
      (y*singularCIRScaleDensity ν α c β y)) volume 0 T := by
  let S := singularCIRScaleDensity ν α c β
  let f := fun y : ℝ => (∫ z in (0:ℝ)..y, S z)/(y*S y)
  have hS : Continuous S := continuous_singularCIRScaleDensity hc hβ
  have hPow₀ : Tendsto (fun y : ℝ => y^β) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hβ.ne'] using
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hLimit : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (tendsto_singularCIRScale_ratio (ν := ν) (α := α) hc hβ).mul hPow₀
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hS₀ : S y ≠ 0 := by
      simp only [S,singularCIRScaleDensity,ite_eq_left hy]
      positivity
    change (∫ z in (0:ℝ)..y, S z)/(y^(β+1)*S y)*y^β = f y
    dsimp only [f]
    rw [Real.rpow_add hy,Real.rpow_one]
    field_simp [hy.ne',hS₀,show y^β ≠ 0 from (Real.rpow_pos_of_pos hy _).ne']
  have hCont : ContinuousOn f (Icc 0 T) := by
    intro y hy
    rcases hy.1.eq_or_lt with he | hy₀
    · subst y
      apply ContinuousWithinAt.mono (t := Ici (0:ℝ))
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        change Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0))
        simpa only [f,intervalIntegral.integral_same,zero_div] using hLimit
      · exact fun _ h => h.1
    · have hNumerator := (hS.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
      have hDen : ContinuousAt (fun z => z*S z) y := continuousAt_id.mul hS.continuousAt
      have hS₀ : S y ≠ 0 := by
        simp only [S,singularCIRScaleDensity,ite_eq_left hy₀]
        positivity
      exact (hNumerator.div hDen (mul_ne_zero hy₀.ne' hS₀)).continuousWithinAt
  exact hCont.intervalIntegrable_of_Icc hT

end DufetelleMath.MathematicalFinance
