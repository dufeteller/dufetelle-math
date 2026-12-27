/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The Gaussian covariance and scalar price test for the two-fixing
structural sensitivity example. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Increasing functions have strictly positive covariance when both are
strictly increasing and the input law charges two separated tails. -/
theorem twoFixing_covariance_pos_of_strictMono
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) {C D a b : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) (hab : a < b)
    (ha : 0 < μ (Iio a)) (hb : 0 < μ (Ioi b)) :
    0 < cov[f, g; μ] := by
  have hfTop := memLp_top_of_bound (μ := μ) hf.monotone.measurable.aestronglyMeasurable C
    (ae_of_all μ (by simpa only [Real.norm_eq_abs] using hC))
  have hgTop := memLp_top_of_bound (μ := μ) hg.monotone.measurable.aestronglyMeasurable D
    (ae_of_all μ (by simpa only [Real.norm_eq_abs] using hD))
  have hf₂ : MemLp f 2 μ := hfTop.mono_exponent le_top
  have hg₂ : MemLp g 2 μ := hgTop.mono_exponent le_top
  have hf₁ := hf₂.integrable (by norm_num)
  have hg₁ := hg₂.integrable (by norm_num)
  have hfg : Integrable (fun x => f x * g x) μ := by
    change Integrable (f * g) μ
    exact hf₁.mul_of_top_left hgTop
  let H := fun p : ℝ × ℝ => (f p.1 - f p.2) * (g p.1 - g p.2)
  let A := fun p : ℝ × ℝ => f p.1 * g p.1
  let B := fun p : ℝ × ℝ => f p.1 * g p.2
  let F := fun p : ℝ × ℝ => g p.1 * f p.2
  let G := fun p : ℝ × ℝ => f p.2 * g p.2
  have hA : Integrable A (μ.prod μ) := hfg.comp_fst μ
  have hB : Integrable B (μ.prod μ) := hf₁.mul_prod hg₁
  have hF : Integrable F (μ.prod μ) := hg₁.mul_prod hf₁
  have hG : Integrable G (μ.prod μ) := hfg.comp_snd μ
  have hSplit : H = ((A - B) - F) + G := by
    funext p
    dsimp only [H,A,B,F,G,Pi.sub_apply,Pi.add_apply]
    ring
  have hInt : Integrable H (μ.prod μ) := by
    rw [hSplit]
    exact ((hA.sub hB).sub hF).add hG
  have hNonneg : 0 ≤ H := by
    intro p
    rcases le_total p.1 p.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.monotone h))
        (sub_nonpos.mpr (hg.monotone h))
    · exact mul_nonneg (sub_nonneg.mpr (hf.monotone h)) (sub_nonneg.mpr (hg.monotone h))
  have hTail : Iio a ×ˢ Ioi b ⊆ Function.support H := by
    intro p hp
    have h : p.1 < p.2 := hp.1.trans (hab.trans hp.2)
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hf h)) (sub_neg.mpr (hg h))).ne'
  have hPos : 0 < ∫ p, H p ∂μ.prod μ := by
    apply (integral_pos_iff_support_of_nonneg hNonneg hInt).2
    apply lt_of_lt_of_le _ (measure_mono hTail)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ha.ne' hb.ne'
  have hTwo : (∫ p, H p ∂μ.prod μ) = 2 * cov[f, g; μ] := by
    rw [hSplit,integral_add' ((hA.sub hB).sub hF) hG,integral_sub' (hA.sub hB) hF,
      integral_sub' hA hB]
    dsimp only [A,B,F,G]
    rw [integral_fun_fst (fun x => f x * g x),integral_prod_mul,integral_prod_mul,
      integral_fun_snd (fun x => f x * g x),
      covariance_eq_sub hf₂ hg₂]
    simp only [probReal_univ,one_smul,Pi.mul_apply]
    ring
  rw [hTwo] at hPos
  linarith

/-- Averaging over any fixed probability law preserves strict monotonicity
under an affine change of positive slope. -/
theorem twoFixing_affineRegression_strictMono
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {b : ℝ → ℝ}
    (hb : StrictMono b) {B a : ℝ} (hB : ∀ x, |b x| ≤ B) (ha : 0 < a) (c : ℝ) :
    let regression := fun x : ℝ => ∫ z, b (a*x+c+z) ∂ν
    StrictMono regression ∧ ∀ x, |regression x| ≤ B := by
  intro regression
  have hI (x : ℝ) : Integrable (fun z => b (a*x+c+z)) ν := by
    apply Integrable.of_bound
    · exact (hb.monotone.measurable.comp (by fun_prop)).aestronglyMeasurable
    · exact ae_of_all ν fun z => by simpa only [Real.norm_eq_abs] using hB (a*x+c+z)
  refine ⟨?_,fun x => ?_⟩
  · intro x y hxy
    have hxy' := mul_lt_mul_of_pos_left hxy ha
    have hDiff (z : ℝ) : 0 < b (a*y+c+z)-b (a*x+c+z) := by
      apply sub_pos.mpr (hb _)
      linarith
    have hInt := (hI y).sub (hI x)
    have hPos := (integral_pos_iff_support_of_nonneg (μ := ν) (fun z => (hDiff z).le) hInt).2
      (by simp [Function.support,fun z => (hDiff z).ne'])
    rw [integral_sub (hI y) (hI x)] at hPos
    exact sub_pos.mp hPos
  · calc
      |regression x| ≤ ∫ z, |b (a*x+c+z)| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := ν) (fun z => b (a*x+c+z)))
      _ ≤ ∫ _ : ℝ, B ∂ν :=
        integral_mono_of_nonneg (ae_of_all ν fun _ => abs_nonneg _) (integrable_const _)
          (ae_of_all ν fun z => hB (a*x+c+z))
      _ = B := by simp

/-- In a nondegenerate conditional Gaussian law of the first price, a
positive regression slope gives a strictly positive covariance of the
two increasing payoff factors. -/
theorem twoFixing_gaussianRegression_covariance_pos
    {g b : ℝ → ℝ} (hg : StrictMono g) (hb : StrictMono b)
    {G B a : ℝ} (hG : ∀ x, |g x| ≤ G) (hB : ∀ x, |b x| ≤ B) (ha : 0 < a)
    (c m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let regression := fun x : ℝ => ∫ z, b (a*x+c+z) ∂ν
    0 < cov[g, regression; gaussianReal m v] := by
  intro regression
  obtain ⟨hMono,hBound⟩ := twoFixing_affineRegression_strictMono ν hb hB ha c
  refine twoFixing_covariance_pos_of_strictMono _ hg hMono hG hBound
    (show (0:ℝ) < 1 by norm_num) ?_ ?_
  · apply pos_iff_ne_zero.2
    intro h
    have := (gaussianReal_absolutelyContinuous' m hv) h
    simp at this
  · apply pos_iff_ne_zero.2
    intro h
    have := (gaussianReal_absolutelyContinuous' m hv) h
    simp at this

/-- The conditional covariance given the later price is the Schur
complement of the unconditional Gaussian covariance matrix. -/
theorem twoFixing_gaussianConditionalCovariance
    {a₀ σ s t R : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) (hs : 0 ≤ s) (hst : s < t)
    (hR : 0 < R) :
    let cross := Real.sqrt a₀ * σ * R
    cross - (a₀*s)*cross/(a₀*t) =
      Real.sqrt a₀ * σ * (1-s/t) * R ∧
      0 < Real.sqrt a₀ * σ * (1-s/t) * R := by
  have ht := hs.trans_lt hst
  intro cross
  constructor
  · dsimp only [cross]
    field_simp
  · exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.2 ha₀) hσ)
      (sub_pos.mpr ((div_lt_iff₀ ht).2 (by simpa using hst)))) hR

/-- The covariance of the two payoff factors under the independent
Gaussian bridge and residual representation is strictly positive.
The bridge variance need only be positive and the residual law may
also be degenerate. -/
theorem twoFixing_gaussianAffinePair_covariance_pos
    {g b : ℝ → ℝ} (hg : StrictMono g) (hb : StrictMono b)
    {G B a : ℝ} (hG : ∀ x, |g x| ≤ G) (hB : ∀ x, |b x| ≤ B) (ha : 0 < a)
    (c m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    0 < cov[(fun p : ℝ × ℝ => g p.1), (fun p : ℝ × ℝ => b (a*p.1+c+p.2));
      (gaussianReal m v).prod ν] := by
  let μ := gaussianReal m v
  let X := fun p : ℝ × ℝ => g p.1
  let Y := fun p : ℝ × ℝ => b (a*p.1+c+p.2)
  let r := fun x : ℝ => ∫ z, b (a*x+c+z) ∂ν
  have hX : Measurable X := hg.monotone.measurable.comp measurable_fst
  have hY : Measurable Y := hb.monotone.measurable.comp (by fun_prop)
  have hXTop := memLp_top_of_bound (μ := μ.prod ν) hX.aestronglyMeasurable G
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hG p.1)
  have hYTop := memLp_top_of_bound (μ := μ.prod ν) hY.aestronglyMeasurable B
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hB (a*p.1+c+p.2))
  have hX₂ : MemLp X 2 (μ.prod ν) := hXTop.mono_exponent le_top
  have hY₂ : MemLp Y 2 (μ.prod ν) := hYTop.mono_exponent le_top
  have hProduct : Integrable (X*Y) (μ.prod ν) :=
    (hX₂.integrable (by norm_num)).mul_of_top_left hYTop
  have hXint : (∫ p, X p ∂μ.prod ν) = ∫ x, g x ∂μ := by
    simp [X,integral_fun_fst]
  have hYint : (∫ p, Y p ∂μ.prod ν) = ∫ x, r x ∂μ :=
    integral_prod Y (hY₂.integrable (by norm_num))
  have hXYint : (∫ p, (X*Y) p ∂μ.prod ν) = ∫ x, (g*r) x ∂μ := by
    rw [integral_prod _ hProduct]
    simp only [X,Y,r,Pi.mul_apply,integral_const_mul]
  obtain ⟨hr,hR⟩ := twoFixing_affineRegression_strictMono ν hb hB ha c
  have hg₂ : MemLp g 2 μ := (memLp_top_of_bound hg.monotone.measurable.aestronglyMeasurable G
    (ae_of_all μ (by simpa only [Real.norm_eq_abs] using hG))).mono_exponent le_top
  have hr₂ : MemLp r 2 μ := (memLp_top_of_bound hr.monotone.measurable.aestronglyMeasurable B
    (ae_of_all μ (by simpa only [Real.norm_eq_abs] using hR))).mono_exponent le_top
  change 0 < cov[X,Y; μ.prod ν]
  rw [covariance_eq_sub hX₂ hY₂, hXYint, hXint, hYint, ← covariance_eq_sub hg₂ hr₂]
  exact twoFixing_gaussianRegression_covariance_pos hg hb hG hB ha c m hv ν

/-- On the active post-correlation interval, conditioning on the later
price leaves bridge variance (a₀s(1-s/t)). The slope of the factor
regression on the earlier price equals the early integrated correlation
times the volatility ratio, divided by (s). -/
theorem twoFixing_gaussianBridge_variance_and_slope
    {a₀ σ s t R : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) (hs : 0 < s) (hst : s < t)
    (hR : 0 < R) :
    let bridge := a₀*s-(a₀*s)^2/(a₀*t)
    let cross := Real.sqrt a₀ * σ * R
    bridge = a₀*s*(1-s/t) ∧ 0 < bridge ∧
      (cross-(a₀*s)*cross/(a₀*t))/bridge = cross/(a₀*s) ∧ 0 < cross/(a₀*s) := by
  have ht := hs.trans hst
  have htan : 0 < 1-s/t := sub_pos.2 ((div_lt_iff₀ ht).2 (by simpa using hst))
  intro bridge cross
  have hBridge : bridge = a₀*s*(1-s/t) := by
    dsimp only [bridge]
    field_simp [htan.ne', sub_ne_zero.mpr (ne_of_gt hst)]
  have hCov : cross-(a₀*s)*cross/(a₀*t) = cross*(1-s/t) := by
    dsimp only [cross]
    field_simp [htan.ne', sub_ne_zero.mpr (ne_of_gt hst)]
  refine ⟨hBridge,hBridge ▸ ?_,?_,?_⟩
  · exact mul_pos (mul_pos ha₀ hs) htan
  · rw [hBridge,hCov]
    field_simp [htan.ne', sub_ne_zero.mpr (ne_of_gt hst)]
  · exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.2 ha₀) hσ) hR) (mul_pos ha₀ hs)

/-- The Gaussian price semigroup applied to the price generator of the
cosine payoff is a nonzero sinusoid with its expected damping. -/
theorem twoFixing_gaussian_cosine_generator (m : ℝ) (v : ℝ≥0) :
    (∫ x, (Real.sin x - Real.cos x)/2 ∂gaussianReal m v) =
      Real.exp (-(v : ℝ)/2) * (Real.sin m - Real.cos m)/2 := by
  let μ := gaussianReal m v
  let f := fun x : ℝ => Complex.exp ((x : ℂ)*Complex.I)
  have hF : Integrable f μ := by
    apply Integrable.of_bound (C := 1)
    · exact (show Continuous f by unfold f; fun_prop).aestronglyMeasurable
    · exact ae_of_all μ fun x => by simp [f,Complex.norm_exp]
  have hcf : (∫ x, f x ∂μ) = Complex.exp (m * Complex.I - v / 2) := by
    have h := charFun_gaussianReal (μ := m) (v := v) 1
    rw [charFun_apply_real] at h
    simpa only [f,μ,Complex.ofReal_one,one_mul,one_pow,mul_one,mul_comm Complex.I] using h
  have hCos : (∫ x, Real.cos x ∂μ) = Real.exp (-(v : ℝ)/2) * Real.cos m := by
    have h := integral_re hF
    rw [hcf] at h
    simpa [f,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,neg_div]
      using h
  have hSin : (∫ x, Real.sin x ∂μ) = Real.exp (-(v : ℝ)/2) * Real.sin m := by
    have h := integral_im hF
    rw [hcf] at h
    simpa [f,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,neg_div]
      using h
  have hISin : Integrable Real.sin μ :=
    Integrable.of_bound Real.continuous_sin.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x)
  have hICos : Integrable Real.cos μ :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one x)
  change (∫ x, (Real.sin x - Real.cos x)/2 ∂μ) = _
  rw [integral_div,integral_sub hISin hICos,hSin,hCos]
  ring

/-- Every nonnegative Gaussian semigroup time has a strictly positive
cosine-generator response at phase π. -/
theorem twoFixing_gaussian_cosine_generator_pos_at_pi (v : ℝ≥0) :
    0 < ∫ x, (Real.sin x - Real.cos x)/2 ∂gaussianReal Real.pi v := by
  rw [twoFixing_gaussian_cosine_generator,Real.sin_pi,Real.cos_pi,sub_neg_eq_add,zero_add,mul_one]
  positivity

end DufetelleMath.MathematicalFinance
