/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! A sublinear differential inequality for even stochastic moments. -/

open Real MeasureTheory Set Filter
open scoped Topology NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- An absolutely continuous nonnegative function starting from zero
satisfies the sublinear growth bound obtained by dividing its
differential inequality by a regularized fractional power. -/
theorem rpow_inv_le_integral_of_deriv_le {f g : ℝ → ℝ} {a b n C : ℝ}
    (hab : a ≤ b) (hn : 1 ≤ n) (hC : 0 ≤ C) (hf : AbsolutelyContinuousOnInterval f a b)
    (hf₀ : f a = 0) (hfNonneg : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hg : IntervalIntegrable g volume a b)
    (hgNonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ g t)
    (hDeriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv f t ≤ n*C*g t*(f t)^(1-1/n)) :
    (f b)^(1/n) ≤ C*(∫ t in a..b, g t) := by
  let p := 1/n
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hp : 0 < p := one_div_pos.mpr hn₀
  have hp₁ : p ≤ 1 := (div_le_iff₀ hn₀).2 (by simpa using hn)
  have hpn : p*n = 1 := one_div_mul_cancel hn₀.ne'
  have hApprox (ε : ℝ) (hε : 0 < ε) : (f b+ε)^p-ε^p ≤ C*(∫ t in a..b, g t) := by
    let ψ := fun x : ℝ => (x+ε)^p
    let K := Real.toNNReal (p*ε^(p-1))
    have hψ (x : ℝ) (hx : 0 ≤ x) : HasDerivAt ψ (p*(x+ε)^(p-1)) x := by
      have hh := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (add_pos_of_nonneg_of_pos hx hε).ne')).comp x
        ((hasDerivAt_id x).add_const ε)
      simpa only [ψ,Function.comp_def,id_eq,mul_one] using hh
    have hLip : LipschitzOnWith K ψ (Ici 0) := by
      apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
        (fun x hx => (hψ x hx).differentiableAt)
      intro x hx
      rw [show deriv ψ x = p*(x+ε)^(p-1) from (hψ x hx).deriv]
      change (↑‖p*(x+ε)^(p-1)‖₊ : ℝ) ≤ (K : ℝ)
      rw [coe_nnnorm,Real.norm_of_nonneg (mul_nonneg hp.le
        (Real.rpow_nonneg (add_pos_of_nonneg_of_pos hx hε).le _)),
        Real.coe_toNNReal _ (mul_nonneg hp.le (Real.rpow_nonneg hε.le _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left hx) (sub_nonpos.mpr hp₁)) hp.le
    have hAC := hLip.comp_absolutelyContinuousOnInterval
      (show MapsTo f (uIcc a b) (Ici 0) from fun t ht =>
        hfNonneg t (by simpa only [uIcc_of_le hab] using ht)) hf
    have hDiff : ∀ᵐ t ∂volume.restrict (Icc a b), deriv (ψ ∘ f) t ≤ C*g t := by
      filter_upwards [hDeriv,hgNonneg,ae_restrict_mem measurableSet_Icc,
        hf.ae_differentiableAt.filter_mono ae_restrict_le] with t hd hg₀ ht hft
      have hf₀' := hfNonneg t ht
      have hF := (hft (by simpa only [uIcc_of_le hab] using ht)).hasDerivAt
      rw [((hψ (f t) hf₀').comp t hF).deriv]
      change (p*(f t+ε)^(p-1))*deriv f t ≤ C*g t
      have hP : 0 ≤ p*(f t+ε)^(p-1) := by positivity
      have hR : (f t)^(1-p) ≤ (f t+ε)^(1-p) :=
        Real.rpow_le_rpow hf₀' (le_add_of_nonneg_right hε.le) (sub_nonneg.mpr hp₁)
      calc
        _ ≤ (p*(f t+ε)^(p-1))*(n*C*g t*(f t)^(1-p)) :=
          mul_le_mul_of_nonneg_left hd hP
        _ ≤ (p*(f t+ε)^(p-1))*(n*C*g t*(f t+ε)^(1-p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR
            (mul_nonneg (mul_nonneg hn₀.le hC) hg₀)) hP
        _ = C*g t := by
          rw [show (p*(f t+ε)^(p-1))*(n*C*g t*(f t+ε)^(1-p)) =
            (p*n)*(C*g t)*((f t+ε)^(p-1)*(f t+ε)^(1-p)) by ring,
            ← Real.rpow_add (add_pos_of_nonneg_of_pos hf₀' hε),
            show p-1+(1-p) = 0 by ring,Real.rpow_zero,hpn,one_mul,mul_one]
    have h := intervalIntegral.integral_mono_ae_restrict hab hAC.intervalIntegrable_deriv
      (hg.const_mul C) hDiff
    rw [hAC.integral_deriv_eq_sub,intervalIntegral.integral_const_mul] at h
    simpa only [Function.comp_def,ψ,hf₀,zero_add] using h
  have hCont : Continuous (fun ε : ℝ => (f b+ε)^p-ε^p) :=
    ((Real.continuous_rpow_const hp.le).comp (continuous_const.add continuous_id)).sub
      (Real.continuous_rpow_const hp.le)
  have hT : Tendsto (fun ε : ℝ => (f b+ε)^p-ε^p) (𝓝[>] 0) (𝓝 ((f b)^p)) := by
    have hh := (hCont.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    simpa only [add_zero,Real.zero_rpow hp.ne',sub_zero] using hh
  have hNh : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ) := self_mem_nhdsWithin
  have h' : ∀ᶠ ε in 𝓝[>] (0:ℝ), (f b+ε)^p-ε^p ≤ C*(∫ t in a..b, g t) :=
    Filter.mem_of_superset hNh fun ε hε => hApprox ε hε
  exact le_of_tendsto hT h'

end DufetelleMath.Analysis
