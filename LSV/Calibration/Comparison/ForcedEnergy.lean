/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Prod
import LSV.Calibration.Comparison.Frequency

/-!
# Absorbing the correlation term in a Fourier comparison

The damping coefficients may vanish. With two separate squares the first
channel can track the mixed diffusion and the second a time discount.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Calibration.Comparison.Frequency

theorem forced_dissipation {T L : ℝ} (ht : 0 ≤ T)
    {f g r s v w : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T) (hz : f 0 = 0)
    (hi : IntegrableOn (fun t => f t * g t) (Ioc 0 T))
    (hc : IntegrableOn (fun t => v t ^ 2 + w t ^ 2) (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt f (-(L * g t + (r t ^ 2 + s t ^ 2) * f t) / 2 + r t * v t + s t * w t) t) :
    (f T)^2 + L * (∫ t in Ioc 0 T, f t * g t) ≤
      ∫ t in Ioc 0 T, v t ^ 2 + w t ^ 2 := by
  have ha := hf.mul hf
  have he := ha.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht, Pi.mul_apply, Pi.mul_apply, hz, zero_mul,
    sub_zero, ← pow_two (f T)] at he
  have hd : IntegrableOn (deriv (f * f)) (Ioc 0 T) := ha.intervalIntegrable_deriv.1
  have hh : (∫ t in Ioc 0 T, deriv (f*f) t) ≤
      ∫ t in Ioc 0 T, (-L) * (f t * g t) + (v t ^ 2 + w t ^ 2) := by
    refine integral_mono_ae hd ((hi.const_mul (-L)).add hc) ?_
    filter_upwards [h] with t hp
    rw [(hp.mul hp).deriv]
    nlinarith [sq_nonneg (r t * f t - v t), sq_nonneg (s t * f t - w t)]
  rw [he, integral_add (hi.const_mul (-L)) hc, integral_const_mul] at hh
  linarith


/-- Integrating the two forcing costs controls the signed spectral pairing.
The factors r and s can both vanish, including at the zero factor mode. -/
theorem forced_pairing {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] {T : ℝ} (ht : 0 ≤ T) {L : Ω → ℝ} {f g r s v w : Ω → ℝ → ℝ}
    (hi : Integrable (fun z : Ω × ℝ => f z.1 z.2 * g z.1 z.2)
      (ν.prod (volume.restrict (Ioc 0 T))))
    (hc : ∀ᵐ ξ ∂ν, IntegrableOn (fun t => v ξ t ^ 2 + w ξ t ^ 2) (Ioc 0 T))
    (hk : Integrable (fun ξ => (∫ t in Ioc 0 T, v ξ t ^ 2 + w ξ t ^ 2) / L ξ) ν)
    (h : ∀ᵐ ξ ∂ν, 0 < L ξ ∧ AbsolutelyContinuousOnInterval (f ξ) 0 T ∧ f ξ 0 = 0 ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        HasDerivAt (f ξ) (-(L ξ * g ξ t + (r ξ t ^ 2 + s ξ t ^ 2) * f ξ t) / 2 +
          r ξ t * v ξ t + s ξ t * w ξ t) t) :
    (∫ ξ, (∫ t in Ioc 0 T, f ξ t * g ξ t) ∂ν) ≤
      ∫ ξ, (∫ t in Ioc 0 T, v ξ t ^ 2 + w ξ t ^ 2) / L ξ ∂ν := by
  refine integral_mono_ae hi.integral_prod_left hk ?_
  filter_upwards [h, hi.prod_right_ae,hc] with ξ hξ hiξ hcξ
  obtain ⟨hl,ha,hz,hb⟩ := hξ
  have hh := forced_dissipation ht ha hz (g := g ξ) (r := r ξ) (s := s ξ)
    (v := v ξ) (w := w ξ) hiξ hcξ hb
  rw [le_div_iff₀ hl, mul_comm]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh

variable {ι : Type*} [Fintype ι] {ω w : ι → ℝ} {c : ι → ℂ}
  {μ ν P Q : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {M N : ℂ}

/-- Multiplication by the first moment removes a third shift loss. -/
theorem first_moment_error (h : Tilt ω c μ P M) (g : Tilt ω c ν Q N)
    (hc : ∀ i, ‖c i‖ ≤ w i) (k : ℝ) :
    ‖M * (charFun P k - charFun Q k) - (charFun μ k - charFun ν k)‖ ≤
      (∑ i, w i * gap μ ν (k + ω i)) + (∑ i, w i * gap μ ν (ω i)) := by
  have hn : ‖M - N‖ ≤ ∑ i, w i * gap μ ν (ω i) := by
    rw [tilt_mean h, tilt_mean g, add_sub_add_left_eq_sub]
    simpa using shift_bound (μ := μ) (ν := ν) (ω := ω) hc 0
  have eq : M * (charFun P k - charFun Q k) - (charFun μ k - charFun ν k) =
      ((∑ i, c i * charFun μ (k + ω i)) - ∑ i, c i * charFun ν (k + ω i)) -
      (M - N) * charFun Q k := by
    linear_combination (h k) - (g k)
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add (shift_bound hc k) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans hn

variable {X : Type*} [MeasurableSpace X] {m : Measure X}
  (p q r s : X → Measure ℝ)
  [∀ x, IsProbabilityMeasure (p x)] [∀ x, IsProbabilityMeasure (q x)]
  [∀ x, IsProbabilityMeasure (r x)] [∀ x, IsProbabilityMeasure (s x)]

noncomputable def modeEnergy (m : Measure X) (k : ℝ) :=
  ∫ x, gap (p x) (q x) k * gap (p x) (q x) k ∂m

/-- Here m already incorporates division by the first moment.
The pairing bound is an input. It can allow a positive residual κ. -/
theorem law_eq_of_signed_pairing [IsFiniteMeasure m] (M N : X → ℂ) {κ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (small : 2 * (∑ i, w i) + κ < 1)
    (hm : ∀ k, AEStronglyMeasurable (fun x => gap (p x) (q x) k) m)
    (tilts : ∀ᵐ x ∂m, ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ w i) ∧
      Tilt ω c (p x) (r x) (M x) ∧ Tilt ω c (q x) (s x) (N x))
    (pairing : ∀ k : ℝ,
      let a := fun x => charFun (p x) k - charFun (q x) k
      let b := fun x => M x * (charFun (r x) k - charFun (s x) k)
      Integrable (fun x => inner ℝ (a x) (b x)) m ∧
      (∫ x, inner ℝ (a x) (b x) ∂m) ≤ κ * sSup (Set.range (modeEnergy p q m))) :
    p =ᵐ[m] q := by
  let u := fun k x => gap (p x) (q x) k
  let E := fun k => ∫ x, u k x * u k x ∂m
  let B := sSup (Set.range E)
  let d := ∑ i, w i
  have hn (k x) : 0 ≤ u k x := norm_nonneg _
  have bound (k l x) : ‖u k x * u l x‖ ≤ (4 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _ _) (hn _ _))]
    exact (mul_le_mul (gap_le (p x) (q x) k) (gap_le (p x) (q x) l)
      (hn _ _) (by norm_num)).trans (by norm_num)
  have hi (k l) : Integrable (fun x => u k x * u l x) m :=
    (integrable_const (4 : ℝ)).mono' ((hm k).mul (hm l)) (ae_of_all _ (bound k l))
  have hb : BddAbove (Set.range E) := by
    refine ⟨∫ _ : X, (4 : ℝ) ∂m, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact integral_mono (hi k k) (integrable_const _) (fun x =>
      (le_abs_self _).trans (bound k k x))
  have hu (k) : E k ≤ B := le_csSup hb (Set.mem_range_self k)
  have hj (k) : E k ≤ (2*d+κ) * B := by
    let a := fun x => charFun (p x) k - charFun (q x) k
    let b := fun x => M x * (charFun (r x) k - charFun (s x) k)
    obtain ⟨h₁,b₁⟩ := weighted_pairing k (fun i => k + ω i) hw hi hu
    obtain ⟨h₂,b₂⟩ := weighted_pairing k ω hw hi hu
    have hp : Integrable (fun x => inner ℝ (a x) (b x)) m := (pairing k).1
    have hpp : (∫ x, inner ℝ (a x) (b x) ∂m) ≤ κ * B := (pairing k).2
    have hle := integral_mono_ae (hi k k) ((h₁.add h₂).add hp) (by
      filter_upwards [tilts] with x hx
      obtain ⟨c,hc,ht,hv⟩ := hx
      have hh := mul_le_mul_of_nonneg_right (first_moment_error ht hv hc k) (hn k x)
      have hr := abs_real_inner_le_norm (a x) (a x - b x)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_rev (a x) (b x)] at hr
      have hhs : ‖b x - a x‖ * ‖a x‖ ≤
          (∑ i, w i * u (k + ω i) x) * u k x + (∑ i, w i * u (ω i) x) * u k x := by
        rw [← add_mul]
        exact hh
      simp only [Pi.add_apply]
      change ‖a x‖ * ‖a x‖ ≤ _
      linarith only [hhs,(le_abs_self _).trans hr])
    rw [show (∫ x, ((fun x => (∑ i, w i * u (k + ω i) x) * u k x) +
        (fun x => (∑ i, w i * u (ω i) x) * u k x) +
        (fun x => inner ℝ (a x) (b x))) x ∂m) = _ from integral_add (h₁.add h₂) hp] at hle
    simp only [Pi.add_apply] at hle
    rw [integral_add h₁ h₂] at hle
    unfold E d
    linarith only [hle,hpp,b₁,b₂]
  have hB : B ≤ 0 := by
    have hle : B ≤ (2*d+κ)*B := csSup_le (Set.range_nonempty E) (by
      rintro _ ⟨k,rfl⟩
      exact hj k)
    by_contra! hpos
    exact (not_lt.mpr hle) (mul_lt_of_lt_one_left hpos small)
  apply law_eq_of_modes p q
  intro k
  have hnn : 0 ≤ᵐ[m] (fun x => u k x * u k x) := ae_of_all _ fun x => mul_self_nonneg _
  have hz : E k = 0 := le_antisymm ((hu k).trans hB) (integral_nonneg_of_ae hnn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hi k k)).mp hz] with x hx
  exact mul_self_eq_zero.mp hx

/-- The covariance remainder after multiplication by √M. The bound on
the second raw mode is the Cauchy–Schwarz bound R√N. -/
theorem mixed_mode_bound {M N b R : ℝ} (hb : 0 < b) (hm : b ≤ √M)
    (hn : b ≤ √N) {x y : ℂ} (hy : ‖y‖ ≤ R * √N) :
    ‖(√M : ℂ) * (x / ↑(√M) - y / ↑(√N))‖ ≤
      ‖x - y‖ + R * |M-N| / (2*b) := by
  have pm := hb.trans_le hm
  have pn := hb.trans_le hn
  have pr : 0 ≤ R := nonneg_of_mul_nonneg_left ((norm_nonneg y).trans hy) pn
  have em : (√M : ℂ) ≠ 0 := by exact_mod_cast pm.ne'
  have en : (√N : ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have eq : (√M : ℂ) * (x / ↑(√M) - y / ↑(√N)) =
      x - y + ↑(√N - √M) * (y / ↑(√N)) := by
    rw [Complex.ofReal_sub]
    field_simp
    ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos pn]
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ pn).mpr hy) (abs_nonneg _)).trans ?_
  have hs : |√N - √M| * (√N + √M) = |M - N| := by
    rw [← abs_of_pos (add_pos pn pm)]
    rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt (Real.sqrt_pos.mp pn).le,
      Real.sq_sqrt (Real.sqrt_pos.mp pm).le, abs_sub_comm]
  rw [le_div_iff₀ (by positivity), ← hs]
  have h := mul_le_mul_of_nonneg_left (show 2*b ≤ √N + √M by linarith)
    (mul_nonneg (abs_nonneg (√N - √M)) pr)
  linarith

end LSV.Calibration.Comparison.Frequency
