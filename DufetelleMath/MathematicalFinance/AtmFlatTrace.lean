/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.BlackScholesVega
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Constant-factor ATM reference trace and its leading Hardy
variation. -/

open Real ProbabilityTheory
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The normalized ATM trace for a constant variance factor and a
positive time-averaged leverage. -/
noncomputable def atmFlatTrace (v t bAvg : ℝ) : ℝ :=
  v/Real.sqrt (2*Real.pi*v*bAvg)*Real.exp (-v*t*bAvg/8)

/-- With a constant factor, the normalized weighted ATM density is
the closed-form reference trace. -/
theorem atmFlatTrace_eq_weighted_gaussianDensity
    {v t bAvg : ℝ} (hv : 0 < v) (ht : 0 < t) (hb : 0 < bAvg) (x : ℝ) :
    Real.sqrt t*v*
        gaussianPDFReal (x-v*t*bAvg/2) (Real.toNNReal (v*t*bAvg)) x =
      atmFlatTrace v t bAvg := by
  have hV : 0 < v*t*bAvg := by positivity
  have hT := (Real.sqrt_pos.mpr ht).ne'
  have hE : -(x-(x-v*t*bAvg/2))^2/(2*(v*t*bAvg)) = -v*t*bAvg/8 := by
    field_simp [hV.ne']
    ring
  have hS : 2*Real.pi*(v*t*bAvg) = t*(2*Real.pi*v*bAvg) := by ring
  simp only [gaussianPDFReal_def,Real.coe_toNNReal _ hV.le,hE,hS,Real.sqrt_mul ht.le]
  unfold atmFlatTrace
  field_simp [hT,(Real.sqrt_pos.mpr (show 0 < 2*Real.pi*v*bAvg by positivity)).ne']

/-- The constant-factor normalized trace has the exact relative
derivative from Theorem 28.1, including the negative half Hardy
term. The quantity h is the relative variation of the averaged
leverage. -/
theorem atmFlatTrace_hasDerivAt_relative
    {v t bAvg h : ℝ} (hv : 0 < v) (hb : 0 < bAvg) :
    HasDerivAt (fun θ => atmFlatTrace v t (bAvg*(1+θ*h)))
      (-(1/2+v*t*bAvg/8)*h*atmFlatTrace v t bAvg) 0 := by
  let c := 2*Real.pi*v
  have hc : 0 < c := by dsimp only [c]; positivity
  have hS : 0 < Real.sqrt (c*bAvg) := Real.sqrt_pos.mpr (mul_pos hc hb)
  have hSq : Real.sqrt (c*bAvg)^2 = c*bAvg := Real.sq_sqrt (mul_nonneg hc.le hb.le)
  have hLin : HasDerivAt (fun θ => bAvg*(1+θ*h)) (bAvg*h) 0 := by
    have hl := HasDerivAt.const_add 1 ((hasDerivAt_id (0:ℝ)).mul_const h)
    convert hl.const_mul bAvg using 1 <;> simp
  have hArg := hLin.const_mul c
  have hArg₀ : c*(bAvg*(1+(0:ℝ)*h)) ≠ 0 := by simp [hc.ne',hb.ne']
  have hRoot := hArg.sqrt hArg₀
  have hDiv := (hasDerivAt_const (0:ℝ) v).div hRoot (by simpa using hS.ne')
  have hExp := ((hLin.const_mul (-v*t)).div_const 8).exp
  have hAll := HasDerivAt.mul hDiv hExp
  convert hAll using 1
  · rfl
  · unfold atmFlatTrace
    change -(1/2+v*t*bAvg/8)*h*(v/Real.sqrt (c*bAvg)*Real.exp (-v*t*bAvg/8)) = _
    simp only [Pi.div_apply,zero_mul,add_zero,mul_one,zero_sub]
    field_simp [hS.ne']
    rw [Real.sq_sqrt (mul_nonneg hb.le hc.le)]
    ring

/-- An ATM implied-volatility curve induces the normalized price
speed φ(√t σ/2)(σ + 2t σ′) at each differentiable positive
maturity and positive implied volatility. -/
theorem atmImpliedVol_normalized_price_speed {σ : ℝ → ℝ} {σ' K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (hPos : 0 < σ t) (hσ : HasDerivAt σ σ' t) :
    (2*Real.sqrt t/K)*
      deriv (fun u => forwardBlackScholesPut K K (Real.sqrt u*σ u)) t =
        gaussianPDFReal 0 1 (Real.sqrt t*σ t/2)*(σ t+2*t*σ') := by
  have hS := Real.sqrt_pos.mpr ht
  have hs : HasDerivAt (fun u : ℝ => Real.sqrt u) (1/(2*Real.sqrt t)) t :=
    (hasDerivAt_id t).sqrt ht.ne'
  have hV := hs.mul hσ
  have hP := (forwardBlackScholesPut_hasDerivAt hK hK (mul_pos hS hPos)).comp t hV
  rw [show deriv (fun u => forwardBlackScholesPut K K (Real.sqrt u*σ u)) t = _ from hP.deriv]
  simp only [div_self hK.ne',Real.log_one,zero_div,zero_add]
  field_simp [hK.ne',hS.ne']
  rw [Real.sq_sqrt ht.le]
  ring

/-- Differentiating the ATM normalized speed transmits the market
adjoint to a perturbation of implied volatility and maturity slope. -/
theorem atmImpliedVol_normalized_price_speed_variation {t σ σ' k k' : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z => gaussianPDFReal 0 1 (Real.sqrt t*(σ+z*k)/2)*
      (σ+z*k+2*t*(σ'+z*k')))
      (gaussianPDFReal 0 1 (Real.sqrt t*σ/2)*
        (k+2*t*k'-t*σ/4*(σ+2*t*σ')*k)) 0 := by
  have hLinear (a k : ℝ) : HasDerivAt (fun z => a+z*k) k 0 := by
    convert HasDerivAt.const_add a ((hasDerivAt_id (0:ℝ)).mul_const k) using 1 <;> simp
  have hSlope := (hLinear σ k).add ((hLinear σ' k').const_mul (2*t))
  have hArg := ((hLinear σ k).const_mul (Real.sqrt t)).div_const 2
  have hExp := (((hArg.pow 2).neg).div_const 2).exp
  have hPdf := hExp.const_mul (Real.sqrt (2*Real.pi))⁻¹
  have h := HasDerivAt.mul hPdf hSlope
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  convert h using 1
  norm_num [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
  have hSq := Real.sq_sqrt ht.le
  ring_nf
  rw [hSq]
  ring

end DufetelleMath.MathematicalFinance
