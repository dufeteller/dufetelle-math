/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Local estimates for a short-time comparison of calibrated laws

Deterministic steps on pages 55–56 of the exploratory comparison note.
Time and price are fixed. A conditional law is a measure on the original factor
space. The profile need not be injective, and the law need not have a density
outside the region of comparison. The estimates do not establish regularity of
solutions of a stochastic equation.
-/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace LSV.Calibration.Comparison

noncomputable section

/-- An integral bound and a Hölder modulus control the residual pointwise. -/
theorem residual_le_of_holder_average
    {S : Set ℝ} {R : ℝ → ℝ} {x r α L A : ℝ}
    (hr : 0 < r) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hsub : Icc (x - r) (x + r) ⊆ S)
    (hR : IntegrableOn R S volume) (hR₀ : 0 ≤ᵐ[volume.restrict S] R)
    (hmass : (∫ y in S, R y) ≤ A)
    (hmod : ∀ y ∈ Icc (x - r) (x + r), |R x - R y| ≤ L * |x - y| ^ α) :
    R x ≤ A / (2 * r) + L * r ^ α := by
  have hlo (y : ℝ) (hy : y ∈ Icc (x - r) (x + r)) : R x - L * r ^ α ≤ R y := by
    have hdist : |x - y| ≤ r := abs_le.mpr (by constructor <;> linarith [hy.1, hy.2])
    have h := (le_abs_self (R x - R y)).trans ((hmod y hy).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hα) hL))
    linarith
  have h := setIntegral_ge_of_const_le_real measurableSet_Icc
    (isCompact_Icc.measure_lt_top.ne : volume (Icc (x - r) (x + r)) ≠ ⊤)
    hlo (hR.mono_set hsub)
  rw [Real.volume_real_Icc_of_le (by linarith : x - r ≤ x + r),
    show x + r - (x - r) = 2 * r by ring] at h
  have hu := setIntegral_mono_set hR hR₀ (ae_of_all volume (fun _ hy => hsub hy))
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    (h.trans (hu.trans hmass)))

/-- Taking radius `exp (-β/t)` turns an integrated exponential estimate into a
pointwise one. The two rate restrictions account for concentration and oscillation. -/
theorem residual_le_exp_of_holder_average
    {S : Set ℝ} {R : ℝ → ℝ} {x α A B t β c η k : ℝ}
    (ht : 0 < t) (hα : 0 ≤ α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk₁ : k ≤ c - β) (hk₂ : k ≤ α * β - η)
    (hsub : Icc (x - Real.exp (-β / t)) (x + Real.exp (-β / t)) ⊆ S)
    (hR : IntegrableOn R S volume) (hR₀ : 0 ≤ᵐ[volume.restrict S] R)
    (hmass : (∫ y in S, R y) ≤ A * Real.exp (-c / t))
    (hmod : ∀ y ∈ Icc (x - Real.exp (-β / t)) (x + Real.exp (-β / t)),
      |R x - R y| ≤ B * Real.exp (η / t) * |x - y| ^ α) :
    R x ≤ (A / 2 + B) * Real.exp (-k / t) := by
  refine (residual_le_of_holder_average (Real.exp_pos _) hα
    (mul_nonneg hB (Real.exp_pos _).le) hsub hR hR₀ hmass hmod).trans ?_
  rw [add_mul]
  apply add_le_add
  · calc
      _ = A / 2 * Real.exp ((β - c) / t) := by
        rw [show (β - c) / t = -c / t - -β / t by ring, Real.exp_sub]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith) ht.le)) (by positivity)
  · rw [← Real.exp_mul, mul_assoc, ← Real.exp_add, show η / t + -β / t * α =
        (η - α * β) / t by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) ht.le)) hB

section Fibre

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder on a factor fibre. The cutoff `w`, typically `1 - ψ`, need not be an
indicator. The exponent on its mass is exactly the conjugate reciprocal. -/
theorem weighted_fibre_tail_le
    {w F : Ω → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hw₁ : ∀ᵐ z ∂μ, w z ≤ 1)
    (hF : MemLp F (ENNReal.ofReal p) μ) (hF₀ : 0 ≤ᵐ[μ] F) :
    (∫ z, w z * F z ∂μ) ≤
      (∫ z, w z ∂μ) ^ (1 / q) * (∫ z, F z ^ p ∂μ) ^ (1 / p) := by
  have hpow : ∀ᵐ z ∂μ, w z ^ q ≤ w z := by
    filter_upwards [hw₀, hw₁] with z hz hz'
    exact Real.rpow_le_self_of_le_one hz hz' hpq.symm.lt.le
  have hnn : ∀ᵐ z ∂μ, 0 ≤ w z ^ q :=
    hw₀.mono (fun _ hz => Real.rpow_nonneg hz _)
  have hi : Integrable (fun z => w z ^ q) μ := by
    refine hw.mono' (hw.aemeasurable.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hnn, hpow] with z hz hz'
    exact (Real.norm_of_nonneg hz).le.trans hz'
  have hwq : MemLp w (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff hw.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hpq.symm.nonneg]
    refine hi.congr ?_
    filter_upwards [hw₀] with z hz
    simp only [Real.norm_of_nonneg hz]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm hw₀ hF₀ hwq hF
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg_of_ae hnn) (integral_mono_ae hi hw hpow)
      hpq.symm.one_div_nonneg)
    (Real.rpow_nonneg (integral_nonneg_of_ae
      (hF₀.mono (fun _ hz => Real.rpow_nonneg hz _))) _))

/-- Pointwise extraction from a residual `R x = Q ∫ w dμ`. A lower bound for
the price density `Q` loses rate `δ` before applying Hölder. No uniform upper
bound for `F` on the omitted factor states is used. -/
theorem conditional_tail_le_exp
    {w F : Ω → ℝ} {p q Q M K t k δ : ℝ}
    (hpq : p.HolderConjugate q)
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hw₁ : ∀ᵐ z ∂μ, w z ≤ 1)
    (hF : MemLp F (ENNReal.ofReal p) μ) (hF₀ : 0 ≤ᵐ[μ] F)
    (hMoment : (∫ z, F z ^ p ∂μ) ≤ M)
    (hQ : Real.exp (-δ / t) ≤ Q) (hK : 0 ≤ K)
    (hResidual : Q * (∫ z, w z ∂μ) ≤ K * Real.exp (-k / t)) :
    (∫ z, w z * F z ∂μ) ≤
      K ^ (1 / q) * M ^ (1 / p) * Real.exp (-((k - δ) / q) / t) := by
  have hpos : 0 ≤ ∫ z, w z ∂μ := integral_nonneg_of_ae hw₀
  have hmass : (∫ z, w z ∂μ) ≤ K * Real.exp (-(k - δ) / t) := by
    rw [show -(k - δ) / t = -k / t - -δ / t by ring, Real.exp_sub, ← mul_div_assoc]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hQ hpos).trans hResidual
  have hmpos : 0 ≤ ∫ z, F z ^ p ∂μ :=
    integral_nonneg_of_ae (hF₀.mono (fun _ hz => Real.rpow_nonneg hz _))
  refine (weighted_fibre_tail_le hpq hw hw₀ hw₁ hF hF₀).trans ?_
  have h := mul_le_mul (Real.rpow_le_rpow hpos hmass hpq.symm.one_div_nonneg)
    (Real.rpow_le_rpow hmpos hMoment hpq.one_div_nonneg)
    (Real.rpow_nonneg hmpos _) (Real.rpow_nonneg (hpos.trans hmass) _)
  refine h.trans (le_of_eq ?_)
  rw [Real.mul_rpow hK (Real.exp_pos _).le, ← Real.exp_mul,
    show -(k - δ) / t * (1 / q) = -((k - δ) / q) / t by ring]
  ring

end Fibre

section Smoothing

/-- A mixed derivative of a rescaled planar kernel is bounded by `B / r^4`
on a square of side `2r`. Its square-integral costs only three inverse powers
of the radius after taking the square root. -/
theorem planar_kernel_l2_le
    {g : ℝ × ℝ → ℝ} {x y r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hs : ∀ z ∉ Icc (x - r) (x + r) ×ˢ Icc (y - r) (y + r), g z = 0)
    (hg : ∀ z, |g z| ≤ B / r ^ 4) :
    Real.sqrt (∫ z, g z ^ 2) ≤ 2 * B / r ^ 3 := by
  let S := Icc (x - r) (x + r) ×ˢ Icc (y - r) (y + r)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hu := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (f := fun z => g z ^ 2) (C := (B / r ^ 4) ^ 2) hc.measure_lt_top
    (fun z _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg z) _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [hs z hz]; simp), Real.norm_eq_abs] at hu
  have hvol : volume.real S = (2 * r) ^ 2 := by
    unfold S
    rw [Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Icc_of_le (by linarith : x - r ≤ x + r),
      Real.volume_real_Icc_of_le (by linarith : y - r ≤ y + r)]
    ring
  rw [hvol] at hu
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (le_abs_self _).trans (hu.trans (le_of_eq ?_))⟩
  field_simp

/-- Cauchy–Schwarz for the weak pairing of a test derivative with a primitive. -/
theorem primitive_pairing_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g U : Ω → ℝ} (hg : MemLp g 2 μ) (hU : MemLp U 2 μ) :
    |∫ z, g z * U z ∂μ| ≤ Real.sqrt (∫ z, g z ^ 2 ∂μ) * Real.sqrt (∫ z, U z ^ 2 ∂μ) := by
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have hU' : MemLp U (ENNReal.ofReal 2) μ := by simpa using hU
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg' hU'
  have hn := norm_integral_le_integral_norm (μ := μ) (fun z => g z * U z)
  simp only [norm_mul, Real.norm_eq_abs] at hn
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  exact hn.trans h

/-- Interpolation between a local Hölder modulus and a mixed primitive.
Here `f` is the difference of the densities, `k` a normalized test centred at
`a`, and `g` its signed mixed derivative. The weak pairing is the only input
from the equation for the primitive `U`. -/
theorem local_density_le_of_primitive
    {f k g U : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {r B H α : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hk : Integrable k) (hk₀ : 0 ≤ᵐ[volume] k) (hmass : (∫ z, k z) = 1)
    (hki : Integrable (fun z => k z * f z))
    (hks : ∀ z, k z ≠ 0 → dist a z ≤ r)
    (hmod : ∀ z, dist a z ≤ r → |f a - f z| ≤ H * dist a z ^ α)
    (hg : MemLp g 2) (hU : MemLp U 2)
    (hgs : ∀ z ∉ Icc (a.1 - r) (a.1 + r) ×ˢ Icc (a.2 - r) (a.2 + r), g z = 0)
    (hgb : ∀ z, |g z| ≤ B / r ^ 4)
    (hpair : (∫ z, k z * f z) = ∫ z, g z * U z) :
    |f a| ≤ H * r ^ α + (2 * B / r ^ 3) * Real.sqrt (∫ z, U z ^ 2) := by
  have herr : |f a - ∫ z, k z * f z| ≤ H * r ^ α := by
    have hi := (hk.mul_const (f a)).sub hki
    have h := norm_integral_le_integral_norm (μ := volume) (fun z => k z * f a - k z * f z)
    rw [integral_sub (hk.mul_const _) hki, integral_mul_const, hmass,
      one_mul, Real.norm_eq_abs] at h
    have hu : (∫ z, ‖k z * f a - k z * f z‖) ≤ ∫ z, k z * (H * r ^ α) := by
      apply integral_mono_ae hi.norm (hk.mul_const _)
      filter_upwards [hk₀] with z hz
      change ‖k z * f a - k z * f z‖ ≤ k z * (H * r ^ α)
      by_cases hzero : k z = 0
      · simp [hzero]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left ((hmod z (hks z hzero)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hks z hzero) hα) hH)) hz
    rw [integral_mul_const, hmass, one_mul] at hu
    exact h.trans hu
  have hh := abs_add_le (f a - ∫ z, k z * f z) (∫ z, k z * f z)
  rw [sub_add_cancel] at hh
  refine hh.trans (add_le_add herr ?_)
  rw [hpair]
  exact (primitive_pairing_le hg hU).trans
    (mul_le_mul_of_nonneg_right (planar_kernel_l2_le hr hB hgs hgb) (Real.sqrt_nonneg _))

end Smoothing

/-- The exponentially small scale of the planar smoothing. The rate lost from the
primitive is three times the rate of the radius. -/
theorem local_density_le_exp_of_primitive
    {f k g U : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {r B H E α β c η t d : ℝ}
    (ht : 0 < t) (hr : r = Real.exp (-β / t))
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hE : 0 ≤ E) (hα : 0 ≤ α)
    (hd₁ : d ≤ α * β - η) (hd₂ : d ≤ c - 3 * β)
    (hk : Integrable k) (hk₀ : 0 ≤ᵐ[volume] k) (hmass : (∫ z, k z) = 1)
    (hki : Integrable (fun z => k z * f z))
    (hks : ∀ z, k z ≠ 0 → dist a z ≤ r)
    (hmod : ∀ z, dist a z ≤ r → |f a - f z| ≤ H * Real.exp (η / t) * dist a z ^ α)
    (hg : MemLp g 2) (hU : MemLp U 2)
    (hgs : ∀ z ∉ Icc (a.1 - r) (a.1 + r) ×ˢ Icc (a.2 - r) (a.2 + r), g z = 0)
    (hgb : ∀ z, |g z| ≤ B / r ^ 4)
    (hpair : (∫ z, k z * f z) = ∫ z, g z * U z)
    (henergy : Real.sqrt (∫ z, U z ^ 2) ≤ E * Real.exp (-c / t)) :
    |f a| ≤ (H + 2 * B * E) * Real.exp (-d / t) := by
  have hr₀ : 0 < r := hr.symm ▸ Real.exp_pos _
  refine (local_density_le_of_primitive hr₀ hB (mul_nonneg hH (Real.exp_pos _).le) hα
    hk hk₀ hmass hki hks hmod hg hU hgs hgb hpair).trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [hr, ← Real.exp_mul, mul_assoc, ← Real.exp_add, show η / t + -β / t * α =
        (η - α * β) / t by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) ht.le)) hH
  · refine (mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 2 * B / r ^ 3)).trans ?_
    calc
      _ = 2 * B * E * Real.exp ((3 * β - c) / t) := by
        rw [hr, ← Real.exp_nat_mul, show (3 * β - c) / t =
          -c / t - (↑(3 : ℕ) * (-β / t)) by push_cast; ring, Real.exp_sub]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith) ht.le)) (by positivity)

section TotalVariation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Total variation in the mass convention, for signed real densities with
respect to a common measure. Outside the region with a pointwise estimate, only
the two separate tail masses are used. -/
theorem integrated_total_variation_le_local_add_tails
    {f g : Ω → ℝ} {S : Set Ω} {D A B : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hS : MeasurableSet S) (hfin : μ S < ⊤)
    (hlocal : ∀ z ∈ S, |f z - g z| ≤ D)
    (hleft : (∫ z in Sᶜ, |f z| ∂μ) ≤ A)
    (hright : (∫ z in Sᶜ, |g z| ∂μ) ≤ B) :
    (∫ z, |f z - g z| ∂μ) ≤ D * μ.real S + (A + B) := by
  have hdiff : Integrable (fun z => |f z - g z|) μ := (hf.sub hg).abs
  rw [← integral_add_compl hS hdiff]
  apply add_le_add
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hfin
    intro z hz
    rw [Real.norm_eq_abs, abs_abs]
    exact hlocal z hz
  · have hi : IntegrableOn (fun z => |f z|) Sᶜ μ := hf.abs.integrableOn
    have hj : IntegrableOn (fun z => |g z|) Sᶜ μ := hg.abs.integrableOn
    refine (integral_mono hdiff.integrableOn (hi.add hj)
      (fun z => abs_sub (f z) (g z))).trans ?_
    change (∫ z in Sᶜ, |f z| + |g z| ∂μ) ≤ A + B
    rw [integral_add hi hj]
    exact add_le_add hleft hright

/-- Global exponential trace from a bound on a finite rectangle and two
marginal tail bounds. The masses use absolute values, including for signed data. -/
theorem integrated_total_variation_le_exp
    {f g : Ω → ℝ} {S : Set Ω} {D A B t d : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hS : MeasurableSet S) (hfin : μ S < ⊤)
    (hlocal : ∀ z ∈ S, |f z - g z| ≤ D * Real.exp (-d / t))
    (hleft : (∫ z in Sᶜ, |f z| ∂μ) ≤ A * Real.exp (-d / t))
    (hright : (∫ z in Sᶜ, |g z| ∂μ) ≤ B * Real.exp (-d / t)) :
    (∫ z, |f z - g z| ∂μ) ≤ (D * μ.real S + A + B) * Real.exp (-d / t) := by
  refine (integrated_total_variation_le_local_add_tails hf hg hS hfin hlocal hleft hright).trans
    (le_of_eq ?_)
  ring

/-- The factor tail directly from a price-space residual. At the price `x` the
residual has the disintegration `Q ∫ w dμ`. Only its integral and modulus on a
price interval are assumed small. -/
theorem conditional_tail_le_exp_of_holder_average
    {w F : Ω → ℝ} {p q Q M : ℝ} {S : Set ℝ} {R : ℝ → ℝ}
    {x α A B t β c η k δ : ℝ}
    (hpq : p.HolderConjugate q)
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hw₁ : ∀ᵐ z ∂μ, w z ≤ 1)
    (hF : MemLp F (ENNReal.ofReal p) μ) (hF₀ : 0 ≤ᵐ[μ] F)
    (hMoment : (∫ z, F z ^ p ∂μ) ≤ M)
    (hQ : Real.exp (-δ / t) ≤ Q) (hres : Q * (∫ z, w z ∂μ) = R x)
    (ht : 0 < t) (hα : 0 ≤ α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk₁ : k ≤ c - β) (hk₂ : k ≤ α * β - η)
    (hsub : Icc (x - Real.exp (-β / t)) (x + Real.exp (-β / t)) ⊆ S)
    (hR : IntegrableOn R S volume) (hR₀ : 0 ≤ᵐ[volume.restrict S] R)
    (hmass : (∫ y in S, R y) ≤ A * Real.exp (-c / t))
    (hmod : ∀ y ∈ Icc (x - Real.exp (-β / t)) (x + Real.exp (-β / t)),
      |R x - R y| ≤ B * Real.exp (η / t) * |x - y| ^ α) :
    (∫ z, w z * F z ∂μ) ≤
      (A / 2 + B) ^ (1 / q) * M ^ (1 / p) * Real.exp (-((k - δ) / q) / t) := by
  apply conditional_tail_le_exp hpq hw hw₀ hw₁ hF hF₀ hMoment hQ (by positivity)
  rw [hres]
  exact residual_le_exp_of_holder_average ht hα hA hB hk₁ hk₂ hsub hR hR₀ hmass hmod

private theorem cutoff_test_error_le {w F φ : Ω → ℝ}
    (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z) (hw₁ : ∀ z, w z ≤ 1)
    (hφ : Measurable φ) (hφF : ∀ z, |φ z| ≤ F z) (hF : Integrable F μ) :
    |(∫ z, φ z ∂μ) - ∫ z, (1 - w z) * φ z ∂μ| ≤ ∫ z, w z * F z ∂μ := by
  have hi : Integrable φ μ :=
    hF.mono' hφ.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hφF z)
  have hc : Integrable (fun z => (1 - w z) * φ z) μ := by
    refine hi.bdd_mul (measurable_const.sub hw).aestronglyMeasurable (c := 1) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hw₁ z))]
      exact sub_le_self _ (hw₀ z)
  have ht : Integrable (fun z => w z * F z) μ :=
    hF.bdd_mul hw.aestronglyMeasurable (c := 1) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hw₀ z)]
      exact hw₁ z)
  rw [← integral_sub hi hc]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub hc).abs ht ?_)
  intro z
  change |φ z - (1 - w z) * φ z| ≤ w z * F z
  rw [show φ z - (1 - w z) * φ z = w z * φ z by ring, abs_mul, abs_of_nonneg (hw₀ z)]
  exact mul_le_mul_of_nonneg_left (hφF z) (hw₀ z)

/-- Weighted total variation in dual form, at one price. The local part of each
law has a density after multiplication by the price density `Q`. The two laws
may both have singular parts outside this region. The same bound holds for every
measurable test `φ` dominated by the weight `F`. -/
theorem conditional_weighted_test_gap_le
    {ν σ : Measure Ω} {S : Set Ω} {w F φ f g : Ω → ℝ} {D H Q A B : ℝ}
    (hS : MeasurableSet S) (hfin : σ S < ⊤)
    (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z) (hw₁ : ∀ z, w z ≤ 1)
    (hφ : Measurable φ) (hφF : ∀ z, |φ z| ≤ F z)
    (hFμ : Integrable F μ) (hFν : Integrable F ν)
    (hH : ∀ z ∈ S, F z ≤ H)
    (hf : IntegrableOn f S σ) (hg : IntegrableOn g S σ)
    (hlocal : ∀ z ∈ S, |f z - g z| ≤ D)
    (hQ : 0 < Q)
    (hμ : Q * (∫ z, (1 - w z) * φ z ∂μ) =
      ∫ z in S, ((1 - w z) * φ z) * f z ∂σ)
    (hν : Q * (∫ z, (1 - w z) * φ z ∂ν) =
      ∫ z in S, ((1 - w z) * φ z) * g z ∂σ)
    (hleft : (∫ z, w z * F z ∂μ) ≤ A)
    (hright : (∫ z, w z * F z ∂ν) ≤ B) :
    |(∫ z, φ z ∂μ) - ∫ z, φ z ∂ν| ≤ H * D * σ.real S / Q + (A + B) := by
  let u := fun z => (1 - w z) * φ z
  have hu : Measurable u := (measurable_const.sub hw).mul hφ
  have hub (z : Ω) (hz : z ∈ S) : |u z| ≤ H := by
    unfold u
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw₁ z))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hw₀ z))).trans
      ((hφF z).trans (hH z hz))
  have hum : ∀ᵐ z ∂σ.restrict S, ‖u z‖ ≤ H :=
    (ae_restrict_mem hS).mono (fun z hz => by rw [Real.norm_eq_abs]; exact hub z hz)
  have hi : IntegrableOn (fun z => u z * f z) S σ :=
    hf.bdd_mul hu.aestronglyMeasurable hum
  have hj : IntegrableOn (fun z => u z * g z) S σ :=
    hg.bdd_mul hu.aestronglyMeasurable hum
  have hmid : |(∫ z, u z ∂μ) - ∫ z, u z ∂ν| ≤ H * D * σ.real S / Q := by
    apply (le_div_iff₀ hQ).mpr
    rw [mul_comm, ← abs_of_pos hQ, ← abs_mul, mul_sub, hμ, hν, ← integral_sub hi hj,
      ← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hfin
    intro z hz
    change ‖u z * f z - u z * g z‖ ≤ H * D
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hub z hz) (hlocal z hz) (abs_nonneg _)
      ((abs_nonneg _).trans (hub z hz))
  have ha := (cutoff_test_error_le hw hw₀ hw₁ hφ hφF hFμ).trans hleft
  have hb := (cutoff_test_error_le hw hw₀ hw₁ hφ hφF hFν).trans hright
  rw [abs_sub_comm] at hb
  have h := (abs_sub_le (∫ z, φ z ∂μ) (∫ z, u z ∂μ) (∫ z, φ z ∂ν)).trans
    (add_le_add ha ((abs_sub_le _ (∫ z, u z ∂ν) _).trans (add_le_add hmid hb)))
  exact h.trans (le_of_eq (by ring))

/-- Comparison on the original factor space. The residual bounds can be obtained
with `residual_le_exp_of_holder_average`, and the local density estimate with
`local_density_le_exp_of_primitive`. For `F = 1 + V`, this controls every test
used in the dual formulation of weighted total variation. Both losses of rate
from dividing by the price density are explicit. -/
theorem conditional_weighted_test_gap_le_exp
    {ν σ : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set Ω} {w F φ f g : Ω → ℝ} {D H Q M K p q t d δ k b : ℝ}
    (ht : 0 < t) (hb₁ : b ≤ d - δ) (hb₂ : b ≤ (k - δ) / q)
    (hpq : p.HolderConjugate q) (hK : 0 ≤ K) (hD : 0 ≤ D) (hH₀ : 0 ≤ H)
    (hS : MeasurableSet S) (hfin : σ S < ⊤)
    (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z) (hw₁ : ∀ z, w z ≤ 1)
    (hφ : Measurable φ) (hφF : ∀ z, |φ z| ≤ F z)
    (hFμ : MemLp F (ENNReal.ofReal p) μ) (hFν : MemLp F (ENNReal.ofReal p) ν)
    (hmμ : (∫ z, F z ^ p ∂μ) ≤ M) (hmν : (∫ z, F z ^ p ∂ν) ≤ M)
    (hH : ∀ z ∈ S, F z ≤ H) (hf : IntegrableOn f S σ) (hg : IntegrableOn g S σ)
    (hlocal : ∀ z ∈ S, |f z - g z| ≤ D * Real.exp (-d / t))
    (hQ : Real.exp (-δ / t) ≤ Q)
    (hμ : Q * (∫ z, (1 - w z) * φ z ∂μ) =
      ∫ z in S, ((1 - w z) * φ z) * f z ∂σ)
    (hν : Q * (∫ z, (1 - w z) * φ z ∂ν) =
      ∫ z in S, ((1 - w z) * φ z) * g z ∂σ)
    (hleft : Q * (∫ z, w z ∂μ) ≤ K * Real.exp (-k / t))
    (hright : Q * (∫ z, w z ∂ν) ≤ K * Real.exp (-k / t)) :
    |(∫ z, φ z ∂μ) - ∫ z, φ z ∂ν| ≤
      (H * D * σ.real S + 2 * (K ^ (1 / q) * M ^ (1 / p))) * Real.exp (-b / t) := by
  have hwint (m : Measure Ω) [IsFiniteMeasure m] : Integrable w m := by
    refine Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hw₀ z)]
    exact hw₁ z
  have hF₀ (z : Ω) : 0 ≤ F z := (abs_nonneg _).trans (hφF z)
  have he := ENNReal.one_le_ofReal.mpr hpq.lt.le
  have hL := conditional_tail_le_exp hpq (hwint μ) (ae_of_all μ hw₀) (ae_of_all μ hw₁)
    hFμ (ae_of_all μ hF₀) hmμ hQ hK hleft
  have hR := conditional_tail_le_exp hpq (hwint ν) (ae_of_all ν hw₀) (ae_of_all ν hw₁)
    hFν (ae_of_all ν hF₀) hmν hQ hK hright
  refine (conditional_weighted_test_gap_le hS hfin hw hw₀ hw₁ hφ hφF
    (hFμ.integrable he) (hFν.integrable he) hH hf hg hlocal
    ((Real.exp_pos _).trans_le hQ) hμ hν hL hR).trans ?_
  have hvol : 0 ≤ σ.real S := measureReal_nonneg
  have hM : 0 ≤ M :=
    (integral_nonneg (μ := μ) fun z => Real.rpow_nonneg (hF₀ z) p).trans hmμ
  rw [add_mul]
  apply add_le_add
  · refine (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hQ).trans ?_
    calc
      _ = H * D * σ.real S * Real.exp ((δ - d) / t) := by
        rw [show (δ - d) / t = -d / t - -δ / t by ring, Real.exp_sub]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith) ht.le)) (by positivity)
  · rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hb₂) ht.le)) (by positivity)

end TotalVariation

end

end LSV.Calibration.Comparison
