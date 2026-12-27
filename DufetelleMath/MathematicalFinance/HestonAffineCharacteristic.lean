/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Algebraic certificates behind the Heston affine
characteristic transform. -/

open Complex Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The Heston Riccati field for a price Fourier frequency and a
constant volatility multiplier. -/
noncomputable def hestonCharacteristicRiccati (κ ξ ρ a u : ℝ) (z : ℂ) : ℂ :=
  (ξ:ℂ)^2/2*z^2+((ρ:ℂ)*ξ*a*(I*u)-κ)*z+(a:ℂ)^2*((I*u)^2-I*u)/2

/-- The dissipative terms in the real component of the Riccati
equation are a sum of squares. -/
theorem hestonCharacteristicRiccati_re (κ ξ ρ a u : ℝ) (z : ℂ) :
    (hestonCharacteristicRiccati κ ξ ρ a u z).re =
      (ξ^2/2*z.re-κ)*z.re-((ξ*z.im+ρ*a*u)^2+(1-ρ^2)*a^2*u^2)/2 := by
  unfold hestonCharacteristicRiccati
  norm_num [pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im,
    add_re,sub_re,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

/-- On the imaginary axis only the dissipative terms remain. -/
theorem hestonCharacteristicRiccati_re_on_boundary (κ ξ ρ a u y : ℝ) :
    (hestonCharacteristicRiccati κ ξ ρ a u (I*y)).re =
      -((ξ*y+ρ*a*u)^2+(1-ρ^2)*a^2*u^2)/2 := by
  rw [hestonCharacteristicRiccati_re]
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,one_mul,zero_add]
  ring

theorem hestonCharacteristicRiccati_re_le (κ ξ a u : ℝ) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (z : ℂ) :
    (hestonCharacteristicRiccati κ ξ ρ a u z).re ≤ (ξ^2/2*z.re-κ)*z.re := by
  rw [hestonCharacteristicRiccati_re]
  have h := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  rw [sq_abs,one_pow] at h
  have hn : 0 ≤ (1-ρ^2)*a^2*u^2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
    (sq_nonneg _)
  linarith only [hn,sq_nonneg (ξ*z.im+ρ*a*u)]

/-- Any differentiable Riccati solution with initial exponent in the
closed left half-plane stays there throughout its interval of existence. -/
theorem hestonCharacteristicRiccati_re_nonpos {z : ℝ → ℂ} {κ ξ ρ a u T : ℝ}
    (hz : Continuous z) (hρ : |ρ| ≤ 1) (h₀ : (z 0).re ≤ 0)
    (hDer : ∀ t ∈ Icc 0 T, HasDerivAt z (hestonCharacteristicRiccati κ ξ ρ a u (z t)) t) :
    ∀ t ∈ Icc 0 T, (z t).re ≤ 0 := by
  intro t ht
  let c := fun x : ℝ => ξ^2/2*(z x).re-κ
  let w := fun x : ℝ => Real.exp (-(∫ s in (0:ℝ)..x, c s))*(z x).re
  have hc : Continuous c := by dsimp only [c]; fun_prop
  have hDerW (x : ℝ) (hx : x ∈ Icc 0 T) :
      HasDerivAt w
        (Real.exp (-(∫ s in (0:ℝ)..x, c s))*
          ((hestonCharacteristicRiccati κ ξ ρ a u (z x)).re-c x*(z x).re)) x := by
    have hc' := ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.neg).exp
    have hz' := reCLM.hasFDerivAt.comp_hasDerivAt x (hDer x hx)
    convert hc'.mul hz' using 1
    · rfl
    · simp only [Pi.neg_apply,Function.comp_apply,reCLM_apply]
      ring
  have hw : AntitoneOn w (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun x hx => (hDerW x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hDerW x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hDerW x (interior_subset hx)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (sub_nonpos.mpr (hestonCharacteristicRiccati_re_le κ ξ a u hρ (z x)))
  have hh := hw ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  have hEq : w 0 = (z 0).re := by simp [w]
  rw [hEq] at hh
  exact nonpos_of_mul_nonpos_right (hh.trans h₀) (Real.exp_pos _)

/-- The squared-energy pairing cancels the imaginary part of the linear
coefficient and retains only the real part of the quadratic drift. -/
theorem hestonCharacteristicRiccati_energy (κ ξ ρ a u : ℝ) (z : ℂ) :
    z.re*(hestonCharacteristicRiccati κ ξ ρ a u z).re+
      z.im*(hestonCharacteristicRiccati κ ξ ρ a u z).im =
    (ξ^2/2*z.re-κ)*Complex.normSq z+
      z.re*(hestonCharacteristicRiccati κ ξ ρ a u 0).re+
      z.im*(hestonCharacteristicRiccati κ ξ ρ a u 0).im := by
  unfold hestonCharacteristicRiccati
  norm_num [Complex.normSq_apply,pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im,
    add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

/-- An explicit finite-time bound on the squared Riccati coefficient
whenever the solution starts in the left half-plane. -/
theorem hestonCharacteristicRiccati_normSq_le {z : ℝ → ℂ} {κ ξ ρ a u T : ℝ}
    (hz : Continuous z) (hκ : 0 ≤ κ) (hρ : |ρ| ≤ 1) (h₀ : (z 0).re ≤ 0)
    (hDer : ∀ t ∈ Icc 0 T, HasDerivAt z (hestonCharacteristicRiccati κ ξ ρ a u (z t)) t) :
    ∀ t ∈ Icc 0 T,
      Complex.normSq (z t) ≤ Real.exp t*Complex.normSq (z 0)+
        (Real.exp t-1)*Complex.normSq (hestonCharacteristicRiccati κ ξ ρ a u 0) := by
  let F := hestonCharacteristicRiccati κ ξ ρ a u
  let G := fun t => Complex.normSq (z t)+Complex.normSq (F 0)
  let W := fun t => Real.exp (-t)*G t
  have hRe := hestonCharacteristicRiccati_re_nonpos hz hρ h₀ hDer
  have hG (x : ℝ) (hx : x ∈ Icc 0 T) :
      HasDerivAt G (2*((z x).re*(F (z x)).re+(z x).im*(F (z x)).im)) x := by
    have hr := reCLM.hasFDerivAt.comp_hasDerivAt x (hDer x hx)
    have hi := imCLM.hasFDerivAt.comp_hasDerivAt x (hDer x hx)
    convert ((hr.pow 2).add (hi.pow 2)).add_const (Complex.normSq (F 0)) using 1
    · funext t
      simp only [G,Complex.normSq_apply,Function.comp_apply,reCLM_apply,imCLM_apply,
        Pi.mul_apply,Pi.add_apply,pow_two]
    · simp only [F,reCLM_apply,imCLM_apply,Function.comp_apply,Nat.cast_ofNat]
      ring
  have hBound (x : ℝ) (hx : x ∈ Icc 0 T) :
      2*((z x).re*(F (z x)).re+(z x).im*(F (z x)).im) ≤ G x := by
    dsimp only [F,G]
    rw [hestonCharacteristicRiccati_energy]
    have hn := Complex.normSq_nonneg (z x-F 0)
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hn
    have hC : ξ^2/2*(z x).re-κ ≤ 0 :=
      sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (hRe x hx)).trans hκ)
    have hP := mul_nonpos_of_nonpos_of_nonneg hC (Complex.normSq_nonneg (z x))
    rw [Complex.normSq_apply (z x)] at hP ⊢
    rw [Complex.normSq_apply (F 0)]
    dsimp only [F] at hP hn ⊢
    nlinarith only [hn,hP]
  have hW (x : ℝ) (hx : x ∈ Icc 0 T) : HasDerivAt W
      (Real.exp (-x)*(2*((z x).re*(F (z x)).re+(z x).im*(F (z x)).im)-G x)) x := by
    convert (((hasDerivAt_id x).neg).exp.mul (hG x hx)) using 1
    · rfl
    · simp only [Pi.neg_apply,id_eq]
      ring
  have hMono : AntitoneOn W (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun x hx => (hW x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hW x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hW x (interior_subset hx)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hBound x (interior_subset hx)))
  intro t ht
  have hh := hMono ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  dsimp only [W] at hh
  rw [neg_zero,Real.exp_zero,one_mul,Real.exp_neg,← div_eq_inv_mul] at hh
  have hMain := (div_le_iff₀ (Real.exp_pos t)).mp hh
  dsimp only [G,F] at hMain
  linarith only [hMain]

/-- A two-dimensional linear evolution induces the classical
projective Riccati equation with the stated quadratic, linear and
constant coefficients. -/
theorem hasDerivAt_projective_riccati {n d : ℂ → ℂ} {p q r t : ℂ} (hd₀ : d t ≠ 0)
    (hn : HasDerivAt n ((q/2)*n t+r*d t) t)
    (hd : HasDerivAt d (-p*n t-(q/2)*d t) t) :
    HasDerivAt (fun x => n x/d x) (p*(n t/d t)^2+q*(n t/d t)+r) t := by
  convert hn.div hd hd₀ using 1
  field_simp [hd₀]
  ring

/-- With an integer exponent, the scalar amplitude from the
projective denominator has the exact logarithmic derivative and
requires no logarithm branch. -/
theorem hasDerivAt_projective_amplitude {n d : ℂ → ℂ} {p q t : ℂ} {ν : ℕ}
    (hd₀ : d t ≠ 0)
    (hd : HasDerivAt d (-p*n t-(q/2)*d t) t) :
    HasDerivAt (fun x => Complex.exp (-(ν:ℂ)*q*x/2)/(d x)^ν)
      ((ν:ℂ)*p*(n t/d t)*(Complex.exp (-(ν:ℂ)*q*t/2)/(d t)^ν)) t := by
  have hExp : HasDerivAt (fun x : ℂ => Complex.exp (-(ν:ℂ)*q*x/2))
      (Complex.exp (-(ν:ℂ)*q*t/2)*(-(ν:ℂ)*q/2)) t := by
    have he := ((((hasDerivAt_id t).const_mul (-(ν:ℂ)*q)).div_const 2).cexp)
    convert he using 1 <;> simp
  convert hExp.div (hd.pow ν) (pow_ne_zero _ hd₀) using 1
  cases ν with
  | zero => simp
  | succ ν =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ,Pi.pow_apply]
    field_simp [hd₀]
    ring

end DufetelleMath.MathematicalFinance
