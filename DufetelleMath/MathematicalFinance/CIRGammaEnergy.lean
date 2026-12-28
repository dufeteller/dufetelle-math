/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProductCompensation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Weighted estimates at the natural CIR boundary. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace DufetelleMath.MathematicalFinance

private theorem continuousOn_cirGammaPDF {ν rate a b : ℝ} (hν : 1 ≤ ν) (ha : 0 ≤ a) :
    ContinuousOn (gammaPDFReal ν rate) (Icc a b) := by
  have hw : Continuous (fun x : ℝ => x^(ν-1)) :=
    continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hν))
  have he : Continuous (fun x : ℝ => Real.exp (-(rate*x))) := by fun_prop
  refine ((hw.const_mul (rate^ν/Real.Gamma ν)).mul he).continuousOn.congr ?_
  intro x hx
  simp only [gammaPDFReal,ite_eq_left (ha.trans hx.1),Pi.mul_apply]

/-- The factor generator's gamma moment estimate on a compact interior
interval. In particular it applies when the interval contains the support
of a smooth compact test with positive distance from zero. -/
theorem integral_cirGamma_mul_sq_le_energy {ν rate a b : ℝ} {u : ℝ → ℝ}
    (hν : 1 < ν) (hrate : 0 < rate) (ha : 0 < a) (hab : a ≤ b)
    (hu : ContDiff ℝ 1 u) (hua : u a = 0) (hub : u b = 0) :
    (∫ x in a..b, x*(u x)^2*gammaPDFReal ν rate x) ≤
      (2*ν/rate)*(∫ x in a..b, (u x)^2*gammaPDFReal ν rate x) +
      (4/rate^2)*(∫ x in a..b, x*(deriv u x)^2*gammaPDFReal ν rate x) := by
  have hν₀ : 0 < ν := by linarith
  let π := gammaPDFReal ν rate
  let F := fun x => x*π x*(u x)^2
  let n := fun x => (u x)^2*π x
  let w := fun x => x*(u x)^2*π x
  let g := fun x => x*(deriv u x)^2*π x
  let e := fun x => x*u x*deriv u x*π x
  have hπ : ContinuousOn π (Icc a b) := continuousOn_cirGammaPDF hν.le ha.le
  have hU := hu.continuous.continuousOn (s := Icc a b)
  have hU' := hu.continuous_deriv_one.continuousOn (s := Icc a b)
  have hnC : ContinuousOn n (Icc a b) := (hU.pow 2).mul hπ
  have hwC : ContinuousOn w (Icc a b) := (continuousOn_id.mul (hU.pow 2)).mul hπ
  have hgC : ContinuousOn g (Icc a b) := (continuousOn_id.mul (hU'.pow 2)).mul hπ
  have heC : ContinuousOn e (Icc a b) := ((continuousOn_id.mul hU).mul hU').mul hπ
  have hFC : ContinuousOn F (Icc a b) := (continuousOn_id.mul hπ).mul (hU.pow 2)
  have hn : IntervalIntegrable n volume a b := hnC.intervalIntegrable_of_Icc hab
  have hw : IntervalIntegrable w volume a b := hwC.intervalIntegrable_of_Icc hab
  have hg : IntervalIntegrable g volume a b := hgC.intervalIntegrable_of_Icc hab
  have he : IntervalIntegrable e volume a b := heC.intervalIntegrable_of_Icc hab
  have hDeriv (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt F (ν*n x-rate*w x+2*e x) x := by
    have hp := hasDerivAt_mul_cirGammaPDF hν₀ hrate (ha.trans hx.1)
    have he : ν*(1-x/(ν/rate)) = ν-rate*x := by field_simp
    have hz := (hu.differentiable (by norm_num) x).hasDerivAt.pow 2
    rw [he] at hp
    convert hp.mul hz using 1
    simp only [n,w,e,π,Pi.pow_apply]
    ring
  have hBalance : ν*(∫ x in a..b, n x)-rate*(∫ x in a..b, w x)+2*(∫ x in a..b, e x) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFC hDeriv
      (((hn.const_mul ν).sub (hw.const_mul rate)).add (he.const_mul 2))
    rw [intervalIntegral.integral_add ((hn.const_mul ν).sub (hw.const_mul rate)) (he.const_mul 2),
      intervalIntegral.integral_sub (hn.const_mul ν) (hw.const_mul rate),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    simpa only [F,hua,hub,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using h
  have hYoung : 2*(∫ x in a..b, e x) ≤ (rate/2)*(∫ x in a..b, w x)+(2/rate)*(∫ x in a..b, g x) := by
    have h := intervalIntegral.integral_mono_on hab (he.const_mul 2)
      ((hw.const_mul (rate/2)).add (hg.const_mul (2/rate))) (fun x hx => ?_)
    · rw [intervalIntegral.integral_add (hw.const_mul (rate/2)) (hg.const_mul (2/rate)),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
      exact h
    · have hε : 0 < rate/2 := by positivity
      have hx₀ : 0 ≤ x := ha.le.trans hx.1
      have hY := two_mul_le_add_mul_sq (a := u x) (b := deriv u x) hε
      have hinv : (rate/2)⁻¹ = 2/rate := by rw [← one_div,one_div_div]
      rw [hinv] at hY
      have hY' := mul_le_mul_of_nonneg_right hY (mul_nonneg hx₀ (gammaPDFReal_nonneg hν₀ hrate x))
      dsimp only [e,w,g,π]
      convert hY' using 1 <;> ring
  change (∫ x in a..b, w x) ≤ (2*ν/rate)*(∫ x in a..b, n x)+(4/rate^2)*(∫ x in a..b, g x)
  have h : (∫ x in a..b, w x)*rate ≤ 2*ν*(∫ x in a..b, n x)+4/rate*(∫ x in a..b, g x) := by
    simp only [div_eq_mul_inv] at hYoung ⊢
    linarith only [hBalance,hYoung]
  apply (le_div_iff₀ hrate).mpr at h
  convert h using 1
  field_simp

/-- A derivative bounded by `D / ε` on the cutoff strip `[ε, 2ε]`
costs at most a constant times `ε ^ (ν-1)` in the degenerate gamma energy. -/
theorem integral_cirGamma_cutoff_strip_le {ν rate ε D : ℝ} {w : ℝ → ℝ}
    (hν : 1 < ν) (hrate : 0 < rate) (hε : 0 < ε)
    (hw : ContinuousOn w (Icc ε (2*ε))) (hBound : ∀ x ∈ Icc ε (2*ε), |w x| ≤ D/ε) :
    (∫ x in ε..2*ε, x*(w x)^2*gammaPDFReal ν rate x) ≤
      (rate^ν/Real.Gamma ν)*2^ν*D^2*ε^(ν-1) := by
  have hν₀ : 0 < ν := by linarith
  let c := rate^ν/Real.Gamma ν
  let F := fun x => x*(w x)^2*gammaPDFReal ν rate x
  let C := c*(2*ε)^ν*(D/ε)^2
  have hC : 0 ≤ c := by dsimp only [c]; positivity
  have he : ε ≤ 2*ε := by linarith
  have hFc : ContinuousOn F (Icc ε (2*ε)) :=
    (continuousOn_id.mul (hw.pow 2)).mul (continuousOn_cirGammaPDF hν.le hε.le)
  have hFi : IntervalIntegrable F volume ε (2*ε) := hFc.intervalIntegrable_of_Icc he
  have hb (x : ℝ) (hx : x ∈ Icc ε (2*ε)) : F x ≤ C := by
    have hx₀ : 0 < x := hε.trans_le hx.1
    have hExp : Real.exp (-(rate*x)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrate.le hx₀.le))
    have heq : x*x^(ν-1) = x^ν := by
      rw [mul_comm,← Real.rpow_add_one hx₀.ne',sub_add_cancel]
    have hRpow := Real.rpow_le_rpow hx₀.le hx.2 hν₀.le
    have hSq : (w x)^2 ≤ (D/ε)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound x hx) 2
    have hP : 0 ≤ (2*ε)^ν := by positivity
    have hBase : x^ν*Real.exp (-(rate*x)) ≤ (2*ε)^ν :=
      (mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg hx₀.le ν)).trans (by rwa [mul_one])
    calc
      F x = c*((x^ν*Real.exp (-(rate*x)))*(w x)^2) := by
        simp only [F,c,gammaPDFReal,ite_eq_left hx₀.le,← heq]
        ring
      _ ≤ C := by
        simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul hBase hSq (sq_nonneg _) hP) hC
  have h := intervalIntegral.integral_mono_on he hFi (intervalIntegrable_const (c := C)) hb
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  refine h.trans_eq ?_
  have hPower : ε^ν = ε^(ν-1)*ε := by rw [← Real.rpow_add_one hε.ne',sub_add_cancel]
  dsimp only [C,c]
  rw [Real.mul_rpow zero_le_two hε.le,hPower]
  field_simp
  ring

/-- A family of lower-boundary cutoffs with the standard derivative bound
has vanishing gamma energy as its strip shrinks to zero. -/
theorem tendsto_integral_cirGamma_cutoff_strip_zero {ν rate D : ℝ} (hν : 1 < ν) (hrate : 0 < rate)
    (w : ℝ → ℝ → ℝ) (hw : ∀ ε > 0, ContinuousOn (w ε) (Icc ε (2*ε)))
    (hBound : ∀ ε > 0, ∀ x ∈ Icc ε (2*ε), |w ε x| ≤ D/ε) :
    Tendsto (fun ε => ∫ x in ε..2*ε, x*(w ε x)^2*gammaPDFReal ν rate x) (𝓝[>] 0) (𝓝 0) := by
  have hν₀ : 0 < ν := by linarith
  let C := (rate^ν/Real.Gamma ν)*2^ν*D^2
  have hc : Continuous (fun ε : ℝ => C*ε^(ν-1)) :=
    (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hν.le))).const_mul C
  have hlim : Tendsto (fun ε : ℝ => C*ε^(ν-1)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => C*ε^(ν-1)) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,Real.zero_rpow (sub_pos.mpr hν).ne',mul_zero] using hc.continuousAt (x := (0:ℝ))
    exact h.mono_left nhdsWithin_le_nhds
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hε] with ε hε
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact mul_nonneg (mul_nonneg (hε.le.trans hx.1) (sq_nonneg _)) (gammaPDFReal_nonneg hν₀ hrate x)
  · exact hε.mono fun ε hε => integral_cirGamma_cutoff_strip_le hν hrate hε (hw ε hε) (hBound ε hε)

end DufetelleMath.MathematicalFinance
