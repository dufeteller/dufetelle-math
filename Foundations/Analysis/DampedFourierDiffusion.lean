/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierEvolutionL2
import Foundations.Analysis.WeakFourierPrimitive

/-! Zero-trace weak diffusion for two skew Fourier derivatives. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace DufetelleMath.Analysis

private theorem skew_mode_sq {z : ℂ} (h : conj z = -z) : z ^ 2 = -(‖z‖ ^ 2 : ℝ) := by
  have hre : z.re = 0 := by
    have H := congrArg Complex.re h
    simp only [Complex.conj_re, Complex.neg_re] at H
    linarith
  apply Complex.ext
  · rw [Complex.neg_re, Complex.ofReal_re, pow_two, Complex.mul_re,
      Complex.sq_norm, Complex.normSq_apply, hre]
    ring
  · simp [pow_two, Complex.mul_im, hre]

private theorem re_sq_of_conj_eq_neg (z : ℂ) (h : conj z = -z) : (z ^ 2).re = -‖z‖ ^ 2 := by
  simpa only [Complex.neg_re, Complex.ofReal_re] using congrArg Complex.re (skew_mode_sq h)

/-- Positive constant diffusion and real advection in the first of two skew
Fourier directions give a zero-trace weak solution for a Bochner L² source.
The solution and both derivatives belong to Bochner L² in time. -/
theorem exists_damped_fourier_advection_diffusion {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (v₀ v₁ v₂ : ℝ → H) (c d : ι → ℂ) (κ β : ℝ) (hκ : 0 < κ)
    (hc : ∀ i, conj (c i) = -c i) (hd : ∀ i, conj (d i) = -d i)
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioc 0 T))) (hv₁ : MemLp v₁ 2 (volume.restrict (Ioc 0 T)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ U X Y : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp U 2 μ ∧ MemLp X 2 μ ∧ MemLp Y 2 μ ∧
      (∀ᵐ s ∂μ, ∀ i, ⟪b i,X s⟫_ℂ = c i * ⟪b i,U s⟫_ℂ ∧
        ⟪b i,Y s⟫_ℂ = d i * ⟪b i,U s⟫_ℂ) ∧
      ∀ t ∈ Icc 0 T, ∀ w x y : H,
        (∀ i, ⟪b i,x⟫_ℂ = c i * ⟪b i,w⟫_ℂ) →
        (∀ i, ⟪b i,y⟫_ℂ = d i * ⟪b i,w⟫_ℂ) →
        ⟪w,U t⟫_ℂ = ∫ s in 0..t, ⟪w,v₀ s - U s⟫_ℂ - ⟪x,v₁ s + κ • X s + β • U s⟫_ℂ - ⟪y,v₂ s + κ • Y s⟫_ℂ := by
  intro μ
  let rate (i : ι) := (κ : ℂ) * ((c i)^2 + (d i)^2) + (β : ℂ) * c i - 1
  have jRe (i : ι) : (c i).re = 0 := by
    have H := congrArg Complex.re (hc i)
    simp only [Complex.conj_re,Complex.neg_re] at H
    linarith
  have hrate (i : ι) : -(rate i).re = 1 + κ * (‖c i‖ ^ 2 + ‖d i‖ ^ 2) := by
    dsimp only [rate]
    rw [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.mul_re, Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul, sub_zero, jRe i, mul_zero,add_zero, Complex.add_re,
      re_sq_of_conj_eq_neg _ (hc i),re_sq_of_conj_eq_neg _ (hd i)]
    ring
  let M := max 1 κ⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have h₁ (i : ι) : 1 ≤ -(rate i).re := by
    rw [hrate]
    nlinarith only [mul_nonneg hκ.le (add_nonneg (sq_nonneg ‖c i‖) (sq_nonneg ‖d i‖))]
  have hdom (i : ι) (z : ℝ) (hz : z ≤ ‖c i‖ ^ 2 + ‖d i‖ ^ 2) : z ≤ M * (-(rate i).re) := by
    have hpos : 0 ≤ -(rate i).re := zero_le_one.trans (h₁ i)
    calc
      z ≤ κ⁻¹ * (-(rate i).re) := by
        rw [hrate, mul_add, ← mul_assoc, inv_mul_cancel₀ hκ.ne',one_mul]
        exact hz.trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hκ.le) zero_le_one))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
  have h₂ (i : ι) : ‖c i‖ ^ 2 ≤ M * (-(rate i).re) := hdom i _ (le_add_of_nonneg_right (sq_nonneg _))
  have h₃ (i : ι) : ‖d i‖ ^ 2 ≤ M * (-(rate i).re) := hdom i _ (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨U,X,Y,cU,hzero,hX,hY,hgrad,_,hmode,_⟩ :=
    exists_damped_fourier_evolution_L2_weighted b hT v₀ v₁ v₂ rate c d M hM h₁ h₂ h₃ hv₀ hv₁ hv₂
  have mU : AEStronglyMeasurable U μ :=
    cU.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cU
  have hU : MemLp U 2 μ := by
    refine (memLp_top_of_bound mU B ?_).mono_exponent le_top
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact hB s (Ioc_subset_Icc_self hs)
  refine ⟨U,X,Y,cU,hzero,hU,hX,hY,hgrad,?_⟩
  intro t ht w x y hwx hwy
  have inte (v : ℝ → H) (hv : MemLp v 2 μ) : IntervalIntegrable v volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hi : IntegrableOn v (Ioc 0 T) volume := hv.integrable (by norm_num)
    exact hi.mono_set (Ioc_subset_Ioc_right ht.2)
  refine weak_pairing_of_fourier_primitives b (U t) w x y (fun s => v₀ s - U s)
    (fun s => v₁ s + κ • X s + β • U s) (fun s => v₂ s + κ • Y s) t c d hc hd hwx hwy
    ((inte v₀ hv₀).sub (inte U hU))
    (((inte v₁ hv₁).add (inte _ (hX.const_smul κ))).add (inte _ (hU.const_smul β)))
    ((inte v₂ hv₂).add (inte _ (hY.const_smul κ))) ?_
  intro i
  rw [hmode t ht i]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have hg := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) hgrad
  filter_upwards [hg] with s hs
  simp only [inner_sub_right, inner_add_right, inner_smul_right_eq_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, (hs i).1, (hs i).2, rate]
  ring

/-- The diagonal diffusion generated by two skew Fourier derivatives minus
the identity has a zero-trace weak solution for an L² value and flux source.
Its two derivatives and the solution belong to Bochner L² in time. -/
theorem exists_damped_fourier_diffusion {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (v₀ v₁ v₂ : ℝ → H) (c d : ι → ℂ)
    (hc : ∀ i, conj (c i) = -c i) (hd : ∀ i, conj (d i) = -d i)
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioc 0 T))) (hv₁ : MemLp v₁ 2 (volume.restrict (Ioc 0 T)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ U X Y : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp U 2 μ ∧ MemLp X 2 μ ∧ MemLp Y 2 μ ∧
      (∀ᵐ s ∂μ, ∀ i, ⟪b i,X s⟫_ℂ = c i * ⟪b i,U s⟫_ℂ ∧
        ⟪b i,Y s⟫_ℂ = d i * ⟪b i,U s⟫_ℂ) ∧
      ∀ t ∈ Icc 0 T, ∀ w x y : H,
        (∀ i, ⟪b i,x⟫_ℂ = c i * ⟪b i,w⟫_ℂ) →
        (∀ i, ⟪b i,y⟫_ℂ = d i * ⟪b i,w⟫_ℂ) →
        ⟪w,U t⟫_ℂ = ∫ s in 0..t, ⟪w,v₀ s - U s⟫_ℂ - ⟪x,v₁ s + X s⟫_ℂ - ⟪y,v₂ s + Y s⟫_ℂ := by
  simpa only [one_smul, zero_smul, add_zero] using
    exists_damped_fourier_advection_diffusion b hT v₀ v₁ v₂ c d 1 0 zero_lt_one hc hd hv₀ hv₁ hv₂

/-- The constant diffusion with drift and unit damping has quadratic
spatial regularity for an L² value source. Its time derivative is a Bochner
L² field and each multiplier of at most quadratic growth is realized in L². -/
theorem exists_damped_fourier_advection_diffusion_strong {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T) (v : ℝ → H)
    (c d : ι → ℂ) (κ β : ℝ) (hκ : 0 < κ)
    (hc : ∀ i, conj (c i) = -c i) (hd : ∀ i, conj (d i) = -d i)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let rate (i : ι) := (κ : ℂ) * ((c i)^2 + (d i)^2) + (β : ℂ) * c i - 1
    let A (i : ι) := 1 + κ * (‖c i‖ ^ 2 + ‖d i‖ ^ 2)
    ∃ U W : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp W 2 μ ∧
      (∀ t ∈ Icc 0 T, U t = ∫ s in 0..t, W s) ∧
      (∀ᵐ t ∂μ, ∀ i, ⟪b i, W t⟫_ℂ = rate i * ⟪b i, U t⟫_ℂ + ⟪b i, v t⟫_ℂ) ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪b i, U t⟫_ℂ = forcedFourierMode (rate i) (fun s => ⟪b i, v s⟫_ℂ) t) ∧
      ∀ (σ : ι → ℂ) (K : ℝ), 0 ≤ K → (∀ i, ‖σ i‖ ^ 2 ≤ K * A i ^ 2) →
        ∃ V : ℝ → H, MemLp V 2 μ ∧ (∀ᵐ t ∂μ, ∀ i, ⟪b i, V t⟫_ℂ = σ i * ⟪b i, U t⟫_ℂ) ∧
          (∫⁻ t, ENNReal.ofReal (‖V t‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (K * ∫ t, ‖v t‖ ^ 2 ∂μ) := by
  intro μ rate A
  have one_le_A (i : ι) : 1 ≤ A i := le_add_of_nonneg_right
    (mul_nonneg hκ.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have real_rate (i : ι) : rate i = -(A i : ℂ) + (β : ℂ) * c i := by
    dsimp only [rate, A]
    rw [skew_mode_sq (hc i), skew_mode_sq (hd i)]
    push_cast
    ring
  have rRe (i : ι) : -(rate i).re = A i := by
    have h := congrArg Complex.re (hc i)
    simp only [Complex.conj_re, Complex.neg_re] at h
    have hzero : (c i).re = 0 := by linarith
    simp [real_rate, Complex.mul_re, hzero]
  obtain ⟨U, cU, Uz, eU, mult⟩ :=
    exists_damped_fourier_evolution_L2_strong b hT rate (fun i => (rRe i).symm ▸ one_le_A i) v hv
  let M := 1 + |β| * (1 + κ⁻¹)
  have nM : 0 ≤ M := by positivity
  have dep (i : ι) : ‖rate i‖ ^ 2 ≤ M ^ 2 * (-(rate i).re) ^ 2 := by
    have na : 0 ≤ A i := (zero_le_one.trans (one_le_A i))
    have hcA : ‖c i‖ ^ 2 ≤ κ⁻¹ * A i := by
      change ‖c i‖ ^ 2 ≤ κ⁻¹ * (1 + κ * (‖c i‖ ^ 2 + ‖d i‖ ^ 2))
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      linarith [inv_nonneg.mpr hκ.le, sq_nonneg ‖d i‖]
    have hc₁ : ‖c i‖ ≤ (1 + κ⁻¹) * A i := by
      rw [add_mul, one_mul]
      nlinarith only [one_le_A i, hcA, sq_nonneg (‖c i‖ - 1), sq_nonneg ‖c i‖]
    have hb : ‖rate i‖ ≤ M * A i := by
      rw [real_rate]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg na, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      dsimp only [M]
      rw [add_mul, one_mul, mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hc₁ (abs_nonneg _)) _
    rw [rRe, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  obtain ⟨V, hV, eV, _⟩ := mult rate (M ^ 2) (sq_nonneg _) dep
  refine ⟨U, fun t => V t + v t, cU, Uz, hV.add hv,
    damped_fourier_evolution_eq_primitive b hT rate U V v hV hv eU eV, ?_, eU, ?_⟩
  · filter_upwards [eV] with t ht i
    rw [inner_add_right, ht i]
  · intro σ K hK hσ
    exact mult σ K hK (fun i => by simpa only [rRe i] using hσ i)


end DufetelleMath.Analysis
