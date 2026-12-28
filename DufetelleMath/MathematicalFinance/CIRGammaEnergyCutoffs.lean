/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaEnergy
import Foundations.Probability.GammaHardy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Smooth cutoffs for the two CIR factor energy weights. -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Smooth lower cutoff, equal to zero up to ε and equal to one from 2ε. -/
noncomputable def cirLowerCutoff (ε y : ℝ) : ℝ :=
  smoothTransition (y / ε - 1)

theorem contDiff_cirLowerCutoff (ε : ℝ) : ContDiff ℝ ∞ (cirLowerCutoff ε) := by
  unfold cirLowerCutoff
  exact smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)

theorem cirLowerCutoff_eq_zero {ε y : ℝ} (hε : 0 < ε) (hy : y ≤ ε) :
    cirLowerCutoff ε y = 0 := by
  apply smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  exact (div_le_one hε).2 hy

theorem cirLowerCutoff_eq_one {ε y : ℝ} (hε : 0 < ε) (hy : 2 * ε ≤ y) :
    cirLowerCutoff ε y = 1 := by
  apply smoothTransition.one_of_one_le
  have h := (le_div_iff₀ hε).2 hy
  linarith

private theorem deriv_cirLowerCutoff (ε y : ℝ) :
    deriv (cirLowerCutoff ε) y = deriv smoothTransition (y / ε - 1) / ε := by
  have hC : HasDerivAt (fun z : ℝ => z / ε - 1) (1 / ε) y :=
    ((hasDerivAt_id y).div_const ε).sub_const 1
  have hs := (smoothTransition.contDiff (n := 1) |>.differentiable (by norm_num) (y / ε - 1)).hasDerivAt
  have h := (hs.comp y hC).deriv
  unfold cirLowerCutoff
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_assoc] using h

private theorem deriv_cirLowerCutoff_eq_zero {ε y : ℝ} (hε : 0 < ε) (hy : y ∉ Icc ε (2*ε)) :
    deriv (cirLowerCutoff ε) y = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hy
  rcases hy with hlo | hhi
  · have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 y] cirLowerCutoff ε :=
      by
        filter_upwards [Iio_mem_nhds hlo] with x hx
        exact (cirLowerCutoff_eq_zero hε hx.le).symm
    exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he.symm).deriv
  · have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 y] cirLowerCutoff ε :=
      by
        filter_upwards [Ioi_mem_nhds hhi] with x hx
        exact (cirLowerCutoff_eq_one hε hx.le).symm
    exact ((hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq he.symm).deriv

private theorem exists_cirLowerCutoff_deriv_bound :
    ∃ D : ℝ, ∀ ε > 0, ∀ x ∈ Icc ε (2*ε), |deriv (cirLowerCutoff ε) x| ≤ D / ε := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smoothTransition.contDiff.continuous_deriv_one.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨D, fun ε hε x hx => ?_⟩
  have hpos : 1 ≤ x / ε := (one_le_div hε).2 hx.1
  have hupper : x / ε ≤ 2 := (div_le_iff₀ hε).2 hx.2
  have hstrip : x / ε - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [deriv_cirLowerCutoff, abs_div, abs_of_pos hε]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hD _ hstrip) hε.le

private theorem integral_cirLowerCutoff_deriv_strip {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) :
    (∫ y, g y * (deriv (cirLowerCutoff ε) y)^2) =
      ∫ y in ε..2*ε, g y * (deriv (cirLowerCutoff ε) y)^2 := by
  let u (y : ℝ) := g y * (deriv (cirLowerCutoff ε) y)^2
  have hfun : u = (Icc ε (2*ε)).indicator u := by
    funext y
    by_cases hy : y ∈ Icc ε (2*ε)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      simp only [u, deriv_cirLowerCutoff_eq_zero hε hy, zero_pow (by decide : 2 ≠ 0), mul_zero]
  change (∫ y, u y) = ∫ y in ε..2*ε, u y
  conv_lhs => rw [hfun, integral_indicator measurableSet_Icc]
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- The actual smooth lower cutoff has vanishing derivative energy at both
CIR factor weights, including the heavier weight `1 + y`. -/
theorem tendsto_cirLowerCutoff_derivative_energy {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (i : Bool) :
    Tendsto (fun ε => ∫ y, (if i then 1 + y else 1) * y *
      (deriv (cirLowerCutoff ε) y)^2 * gammaPDFReal ν rate y) (𝓝[>] 0) (𝓝 0) := by
  have hν₀ : 0 < ν := by linarith
  obtain ⟨D, hD⟩ := exists_cirLowerCutoff_deriv_bound
  let w (ε y : ℝ) := y * (deriv (cirLowerCutoff ε) y)^2 * gammaPDFReal ν rate y
  have hbase := tendsto_integral_cirGamma_cutoff_strip_zero hν hr
    (fun ε => deriv (cirLowerCutoff ε))
    (fun ε _ => (contDiff_cirLowerCutoff ε).continuous_deriv (by simp) |>.continuousOn) hD
  have hprod : Tendsto (fun ε => (1+2*ε) * ∫ y in ε..2*ε, w ε y) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => 1+2*ε) := by fun_prop
    have ht : Tendsto (fun ε : ℝ => 1+2*ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [mul_zero, add_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, w] using ht.mul hbase
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hW (ε : ℝ) (hε : 0 < ε) : ContinuousOn (w ε) (Icc ε (2*ε)) :=
    ((continuousOn_id.mul (((contDiff_cirLowerCutoff ε).continuous_deriv (by simp)).pow 2).continuousOn).mul
      (fun x hx => (DufetelleMath.Probability.hasDerivAt_gammaPDFReal_interior ν rate x
        (hε.trans_le hx.1)).continuousAt.continuousWithinAt))
  have hσ : Continuous (fun y : ℝ => if i then 1 + y else 1) := by cases i <;> simp <;> fun_prop
  have hstrip (ε : ℝ) (hε : 0 < ε) :
      (∫ y, (if i then 1 + y else 1) * y *
        (deriv (cirLowerCutoff ε) y)^2 * gammaPDFReal ν rate y) =
        ∫ y in ε..2*ε, (if i then 1 + y else 1) * w ε y := by
    have h := integral_cirLowerCutoff_deriv_strip hε
      (fun y => ((if i then 1 + y else 1) * y) * gammaPDFReal ν rate y)
    convert h using 1
    · congr 1
      funext y
      ring
    · congr 1
      funext y
      dsimp only [w]
      ring
  refine squeeze_zero' ?_ ?_ hprod
  · filter_upwards [hnear] with ε hε
    rw [hstrip ε hε]
    refine intervalIntegral.integral_nonneg (by linarith) (fun y hy => ?_)
    have hy₀ := hε.le.trans hy.1
    have hσ₀ : 0 ≤ (if i then 1 + y else 1) := by
      cases i
      · exact zero_le_one
      · change 0 ≤ 1+y; linarith
    exact mul_nonneg hσ₀ (mul_nonneg (mul_nonneg hy₀ (sq_nonneg _)) (gammaPDFReal_nonneg hν₀ hr _))
  · filter_upwards [hnear] with ε hε
    have he : ε ≤ 2*ε := by linarith
    rw [hstrip ε hε, ← intervalIntegral.integral_const_mul]
    have hWi : IntervalIntegrable (w ε) volume ε (2*ε) := (hW ε hε).intervalIntegrable_of_Icc he
    refine intervalIntegral.integral_mono_on he ((hσ.continuousOn.mul (hW ε hε)).intervalIntegrable_of_Icc he)
      (hWi.const_mul _) (fun y hy => ?_)
    have hσle : (if i then 1 + y else 1) ≤ 1+2*ε := by cases i <;> simp <;> linarith only [hy.2, hε]
    exact mul_le_mul_of_nonneg_right hσle
      (mul_nonneg (mul_nonneg (hε.le.trans hy.1) (sq_nonneg _)) (gammaPDFReal_nonneg hν₀ hr _))

/-- Smooth cutoff at both factor boundaries. Its support lies between
the inner strip and the outer strip at the reciprocal length scale. -/
noncomputable def cirCompactCutoff (ε y : ℝ) : ℝ :=
  cirLowerCutoff ε y * (1 - cirLowerCutoff ε⁻¹ y)

theorem cirCompactCutoff_smooth_support {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (cirCompactCutoff ε) ∧ HasCompactSupport (cirCompactCutoff ε) ∧
      tsupport (cirCompactCutoff ε) ⊆ Ioi 0 := by
  have hc : ContDiff ℝ ∞ (cirCompactCutoff ε) := by
    unfold cirCompactCutoff
    exact (contDiff_cirLowerCutoff ε).mul (contDiff_const.sub (contDiff_cirLowerCutoff ε⁻¹))
  have hs : tsupport (cirCompactCutoff ε) ⊆ Icc ε (2 * ε⁻¹) := by
    refine closure_minimal (fun y hy => ?_) isClosed_Icc
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    apply (Function.mem_support.mp hy)
    rcases hn with hlo | hhi
    · simp [cirCompactCutoff, cirLowerCutoff_eq_zero hε hlo.le]
    · simp [cirCompactCutoff, cirLowerCutoff_eq_one (inv_pos.mpr hε) hhi.le]
  exact ⟨hc, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, fun y hy => hε.trans_le (hs hy).1⟩

/-- The two-sided cutoff takes values in the unit interval. -/
theorem cirCompactCutoff_range (ε y : ℝ) : cirCompactCutoff ε y ∈ Icc (0 : ℝ) 1 := by
  have lo (r : ℝ) : 0 ≤ cirLowerCutoff r y := smoothTransition.nonneg _
  have hi (r : ℝ) : cirLowerCutoff r y ≤ 1 := smoothTransition.le_one _
  refine ⟨mul_nonneg (lo _) (sub_nonneg.mpr (hi _)), ?_⟩
  calc
    _ ≤ 1 * (1 - cirLowerCutoff ε⁻¹ y) := mul_le_mul_of_nonneg_right (hi _) (sub_nonneg.mpr (hi _))
    _ ≤ 1 := by rw [one_mul]; exact sub_le_self _ (lo _)

/-- At a positive factor value the two-sided cutoff is eventually one. -/
theorem eventually_cirCompactCutoff_one {y : ℝ} (hy : 0 < y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cirCompactCutoff ε y = 1 := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos hy), Ioo_mem_nhdsGT (inv_pos.mpr hy)] with ε h₁ h₂
  have hLo : 2 * ε ≤ y := by linarith only [h₁.2]
  have hHi : y ≤ ε⁻¹ := (le_inv_comm₀ hy h₁.1).2 h₂.2.le
  simp [cirCompactCutoff, cirLowerCutoff_eq_one h₁.1 hLo,
    cirLowerCutoff_eq_zero (inv_pos.mpr h₁.1) hHi]

private theorem integrable_gamma_raw_pow {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (n : ℕ) :
    Integrable (fun y => gammaPDFReal ν rate y * y ^ n) := by
  have h : Integrable (fun y : ℝ => y ^ n) (gammaMeasure ν rate) := by
    simpa only [Real.rpow_natCast] using
      DufetelleMath.Probability.integrable_gammaMeasure_rpow (a := ν) (r := rate)
        (t := (n : ℝ)) hν hr (by positivity)
  change Integrable _ (volume.withDensity (fun y => ENNReal.ofReal (gammaPDFReal ν rate y))) at h
  simpa only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hr _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gammaPDFReal ν rate).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp h

private theorem integrable_gamma_cutoff_weight {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (i : Bool) (n : ℕ) :
    Integrable (fun y => (if i then 1 + y else 1) * y^n * gammaPDFReal ν rate y) := by
  cases i
  · change Integrable (fun y => 1 * y^n * gammaPDFReal ν rate y)
    simpa only [one_mul, mul_one, mul_comm] using integrable_gamma_raw_pow hν hr n
  · have h := (integrable_gamma_raw_pow hν hr n).add (integrable_gamma_raw_pow hν hr (n+1))
    refine h.congr (Eventually.of_forall (fun y => ?_))
    simp only [Pi.add_apply, ite_true, pow_succ]
    ring

/-- Both smooth cutoffs converge to the constant factor test in the
mass of either CIR pivot. -/
theorem tendsto_cirCompactCutoff_mass_error {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (i : Bool) (n : ℕ) :
    Tendsto (fun ε => ∫ y, (if i then 1 + y else 1) * y^n * (cirCompactCutoff ε y - 1)^2 *
      gammaPDFReal ν rate y) (𝓝[>] 0) (𝓝 0) := by
  have hν₀ : 0 < ν := by linarith
  let density := gammaPDFReal ν rate
  let σ (y : ℝ) := (if i then 1 + y else 1) * y^n
  let error (ε y : ℝ) := σ y * (cirCompactCutoff ε y - 1)^2 * density y
  have hdom : Integrable (fun y => σ y * density y) := integrable_gamma_cutoff_weight hν₀ hr i n
  have hσ : Continuous σ := by cases i <;> dsimp [σ] <;> fun_prop
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  suffices Tendsto (fun ε => ∫ y, error ε y) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) by
    simpa only [integral_zero, error] using this
  refine tendsto_integral_filter_of_dominated_convergence (F := error) (f := fun _ => (0 : ℝ))
    (fun y => σ y * density y) ?_ (Eventually.of_forall (fun ε => Eventually.of_forall (fun y => ?_))) hdom ?_
  · exact hnear.mono (fun ε hε => ((hσ.mul (((cirCompactCutoff_smooth_support hε).1.continuous.sub
      continuous_const).pow 2)).measurable.mul (measurable_gammaPDFReal ν rate)).aestronglyMeasurable)
  · by_cases hy : 0 ≤ y
    · have hs : 0 ≤ σ y := by
        dsimp only [σ]
        refine mul_nonneg ?_ (pow_nonneg hy _)
        cases i
        · exact zero_le_one
        · change 0 ≤ 1+y; linarith
      have hp : 0 ≤ density y := gammaPDFReal_nonneg hν₀ hr y
      have H := cirCompactCutoff_range ε y
      have hb : (cirCompactCutoff ε y - 1)^2 ≤ 1 := by
        rw [← sq_abs (cirCompactCutoff ε y - 1)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [H.1],
          by linarith only [H.2]⟩) 2).trans_eq (one_pow _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs (sq_nonneg _)) hp)]
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hs) hp
      simpa only [mul_one] using h'
    · have hp : density y = 0 := by simp [density, gammaPDFReal, hy]
      simp [error, hp]
  · apply Eventually.of_forall
    intro y
    by_cases hy : 0 < y
    · refine tendsto_const_nhds.congr' ((eventually_cirCompactCutoff_one hy).mono (fun ε hε => ?_))
      simp [error, hε]
    · have hz : density y = 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt hy) with hneg | hzero
        · simp [density, gammaPDFReal, not_le_of_gt hneg]
        · subst y
          simp [density, gammaPDFReal, Real.zero_rpow (sub_pos.mpr hν).ne']
      simpa only [error, hz, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))

private theorem exists_global_cirLowerCutoff_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε > 0, ∀ y, |deriv (cirLowerCutoff ε) y| ≤ D / ε := by
  obtain ⟨D, hD⟩ := exists_cirLowerCutoff_deriv_bound
  have hD₀ : 0 ≤ D := by
    have h := hD 1 one_pos 1 (by constructor <;> norm_num)
    rw [div_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨D, hD₀, fun ε hε y => ?_⟩
  by_cases hy : y ∈ Icc ε (2 * ε)
  · exact hD ε hε y hy
  · rw [deriv_cirLowerCutoff_eq_zero hε hy, abs_zero]
    exact div_nonneg hD₀ hε.le

private theorem sq_deriv_cirCompactCutoff_le {ε D : ℝ}
    (hD : ∀ y, |deriv (cirLowerCutoff ε⁻¹) y| ≤ D * ε) (y : ℝ) :
    (deriv (cirCompactCutoff ε) y)^2 ≤
      2 * (deriv (cirLowerCutoff ε) y)^2 + 2 * (D * ε)^2 := by
  have lo (r : ℝ) : 0 ≤ cirLowerCutoff r y := smoothTransition.nonneg _
  have hi (r : ℝ) : cirLowerCutoff r y ≤ 1 := smoothTransition.le_one _
  have derivLeft := ((contDiff_cirLowerCutoff ε).differentiable (by simp) y).hasDerivAt
  have derivRight := ((contDiff_cirLowerCutoff ε⁻¹).differentiable (by simp) y).hasDerivAt
  have h := (derivLeft.fun_mul (derivRight.const_sub 1)).deriv
  rw [show deriv (cirCompactCutoff ε) y = _ from h]
  let A := deriv (cirLowerCutoff ε) y
  let B := deriv (cirLowerCutoff ε⁻¹) y
  let U := 1 - cirLowerCutoff ε⁻¹ y
  let V := cirLowerCutoff ε y
  have hU : U ^ 2 ≤ 1 := by
    change (1 - cirLowerCutoff ε⁻¹ y)^2 ≤ _
    exact (pow_le_pow_left₀ (sub_nonneg.mpr (hi _)) (by linarith only [lo ε⁻¹]) 2).trans_eq (one_pow _)
  have hV : V ^ 2 ≤ 1 := (pow_le_pow_left₀ (lo _) (hi _) 2).trans_eq (one_pow _)
  have hB : B ^ 2 ≤ (D * ε)^2 := by
    rw [← sq_abs B]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD y) 2
  change (A * U + V * -B)^2 ≤ 2*A^2 + 2*(D*ε)^2
  have p := mul_le_mul_of_nonneg_left hU (sq_nonneg A)
  have q := mul_le_mul_of_nonneg_right hV (sq_nonneg B)
  nlinarith only [p, q, hB, sq_nonneg (A*U+V*B)]

/-- Constants in the factor direction admit smooth interior cutoffs
with vanishing horizontal mass error and vertical derivative energy
for each of the two gamma weights. -/
theorem tendsto_cirCompactCutoff_derivative_energy {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (i : Bool) :
    Tendsto (fun ε => ∫ y, (if i then 1 + y else 1) * y *
      (deriv (cirCompactCutoff ε) y)^2 * gammaPDFReal ν rate y) (𝓝[>] 0) (𝓝 0) := by
  have hν₀ : 0 < ν := by linarith
  obtain ⟨D, hD₀, hD⟩ := exists_global_cirLowerCutoff_deriv_bound
  let G (y : ℝ) := (if i then 1+y else 1) * y * gammaPDFReal ν rate y
  let energy (cut : ℝ → ℝ) (y : ℝ) := G y * (deriv cut y)^2
  have hG : Integrable G := by
    simpa only [pow_one, G] using integrable_gamma_cutoff_weight hν₀ hr i 1
  have hG₀ (y : ℝ) : 0 ≤ G y := by
    by_cases hy : 0 ≤ y
    · have hσ : 0 ≤ (if i then 1 + y else 1) := by
        cases i
        · exact zero_le_one
        · change 0 ≤ 1+y; linarith
      exact mul_nonneg (mul_nonneg hσ hy) (gammaPDFReal_nonneg hν₀ hr y)
    · simp [G, gammaPDFReal, hy]
  have hNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hLower : Tendsto (fun ε => ∫ y, energy (cirLowerCutoff ε) y) (𝓝[>] 0) (𝓝 0) := by
    convert tendsto_cirLowerCutoff_derivative_energy hν hr i using 1
    funext ε
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by dsimp [energy, G]; ring)
  have hPoly : Continuous (fun ε : ℝ => 2*(D*ε)^2 * ∫ y, G y) := by fun_prop
  have hUpper : Tendsto (fun ε => 2*(D*ε)^2 * ∫ y, G y) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)] using
      (hPoly.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hbound : Tendsto (fun ε => 2 * (∫ y, energy (cirLowerCutoff ε) y) +
      2*(D*ε)^2 * ∫ y, G y) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hLower.const_mul 2).add hUpper
  have hInput : (fun ε => ∫ y, energy (cirCompactCutoff ε) y) =
      (fun ε => ∫ y, (if i then 1 + y else 1) * y *
        (deriv (cirCompactCutoff ε) y)^2 * gammaPDFReal ν rate y) := by
    funext ε
    exact integral_congr_ae (Eventually.of_forall (fun y => by dsimp [energy, G]; ring))
  rw [← hInput]
  refine squeeze_zero' (Eventually.of_forall (fun ε =>
    integral_nonneg (fun y => mul_nonneg (hG₀ y) (sq_nonneg _)))) ?_ hbound
  filter_upwards [hNear] with ε hε
  have hDerivCont := (contDiff_cirLowerCutoff ε).continuous_deriv (by simp)
  have hLowerInt : Integrable (energy (cirLowerCutoff ε)) := by
    refine (hG.mul_const ((D/ε)^2)).mono' (hG.aestronglyMeasurable.mul (hDerivCont.pow 2).aestronglyMeasurable) ?_
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG₀ y) (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (hG₀ y)
      rw [← sq_abs (deriv (cirLowerCutoff ε) y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD ε hε y) 2)
  have h := integral_mono_of_nonneg
    (Eventually.of_forall (fun y => mul_nonneg (hG₀ y) (sq_nonneg (deriv (cirCompactCutoff ε) y))))
    ((hLowerInt.const_mul 2).add (hG.const_mul (2*(D*ε)^2)))
    (Eventually.of_forall (fun y => ?_))
  · simpa only [Pi.add_apply, integral_add (hLowerInt.const_mul 2) (hG.const_mul (2*(D*ε)^2)),
      integral_const_mul] using h
  · have hεinv := inv_pos.mpr hε
    have hb (r : ℝ) : |deriv (cirLowerCutoff ε⁻¹) r| ≤ D * ε := by
      simpa only [div_eq_mul_inv, inv_inv] using hD _ hεinv r
    have hg := mul_le_mul_of_nonneg_left (sq_deriv_cirCompactCutoff_le hb y) (hG₀ y)
    change _ ≤ 2 * energy (cirLowerCutoff ε) y + 2 * (D*ε)^2 * G y
    convert hg using 1
    dsimp only [energy]
    ring

/-- Multiplying by a price profile preserves the mass convergence of the
factor cutoffs. Moment order one also controls the horizontal derivative
of a price test through its own squared profile. -/
theorem tendsto_cirCompactCutoff_tensor_mass_error
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (price : X → ℝ)
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (i : Bool) (n : ℕ) :
    Tendsto (fun ε => ∫ z : X × ℝ, (price z.1 * (cirCompactCutoff ε z.2 - 1))^2 *
      (if i then 1+z.2 else 1) * z.2^n * gammaPDFReal ν rate z.2 ∂μ.prod volume)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_cirCompactCutoff_mass_error hν hr i n).const_mul (∫ x, (price x)^2 ∂μ)
  simpa only [mul_zero] using h.congr' (Eventually.of_forall (fun ε => by
    rw [← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
    ring))

/-- The vertical derivative of a lifted price profile tends to zero in
the two energy weights as the smooth factor cutoffs are removed. -/
theorem tendsto_cirCompactCutoff_tensor_derivative_energy
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (price : X → ℝ)
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (i : Bool) :
    Tendsto (fun ε => ∫ z : X × ℝ, (price z.1 * deriv (cirCompactCutoff ε) z.2)^2 *
      (if i then 1+z.2 else 1) * z.2 * gammaPDFReal ν rate z.2 ∂μ.prod volume)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_cirCompactCutoff_derivative_energy hν hr i).const_mul (∫ x, (price x)^2 ∂μ)
  simpa only [mul_zero] using h.congr' (Eventually.of_forall (fun ε => by
    rw [← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
    ring))

end DufetelleMath.MathematicalFinance
