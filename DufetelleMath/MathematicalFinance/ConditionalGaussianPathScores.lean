/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Gaussian path scores in fixed return coordinates for a changing
conditional mean and a positive affine conditional variance. -/

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The log-density of the real Gaussian location-scale family. -/
noncomputable def conditionalGaussianLogDensity (r μ σ : ℝ) : ℝ :=
  -(Real.log (2*Real.pi))/2 - Real.log σ - ((r-μ)/σ)^2/2

/-- The score with location slope normalized by scale and relative
scale slope. -/
noncomputable def conditionalGaussianScore (r μ σ α β : ℝ) : ℝ :=
  let Z := (r-μ)/σ
  α*Z + β*(Z^2-1)

private theorem hasDerivAt_gaussianCoordinate {μ σ : ℝ → ℝ} {μ₁ β r t : ℝ}
    (hμ : HasDerivAt μ μ₁ t) (hσ : HasDerivAt σ (β*σ t) t)
    (hσ₀ : 0 < σ t) :
    HasDerivAt (fun u => (r-μ u)/σ u) (-(μ₁/σ t)-β*((r-μ t)/σ t)) t := by
  have hh := (hμ.const_sub r).div hσ hσ₀.ne'
  convert hh using 1
  field_simp [hσ₀.ne']

/-- Differentiating the log Gaussian density at a fixed return
coordinate gives the location and scale scores. -/
theorem hasDerivAt_conditionalGaussianLogDensity {μ σ : ℝ → ℝ} {μ₁ β r t : ℝ}
    (hμ : HasDerivAt μ μ₁ t) (hσ : HasDerivAt σ (β*σ t) t)
    (hσ₀ : 0 < σ t) :
    HasDerivAt (fun u => conditionalGaussianLogDensity r (μ u) (σ u))
      (conditionalGaussianScore r (μ t) (σ t) (μ₁/σ t) β) t := by
  have hZ := hasDerivAt_gaussianCoordinate (r := r) hμ hσ hσ₀
  have hLog : HasDerivAt (fun u => Real.log (σ u)) β t := by
    have hh := (Real.hasDerivAt_log hσ₀.ne').comp t hσ
    have he : (σ t)⁻¹*(β*σ t) = β := by field_simp [hσ₀.ne']
    simpa only [Function.comp_def,he] using hh
  have hh := (hLog.const_sub (-(Real.log (2*Real.pi))/2)).sub ((hZ.pow 2).div_const 2)
  change HasDerivAt (fun u => conditionalGaussianLogDensity r (μ u) (σ u)) _ t at hh
  convert hh using 1
  dsimp only [conditionalGaussianScore]
  norm_num
  ring

/-- The positive scale along an affine variance path has logarithmic
derivative equal to half the relative variance derivative. -/
theorem hasDerivAt_conditionalGaussianScale_affine {c A a t : ℝ}
    (hc : 0 < c) (hA : 0 < A+a*t) :
    HasDerivAt (fun u => Real.sqrt (c*(A+a*u)))
      ((a/(2*(A+a*t))) * Real.sqrt (c*(A+a*t))) t := by
  let k := Real.sqrt (c*(A+a*t))
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hc hA)
  have hAffine : HasDerivAt (fun u => c*(A+a*u)) (c*a) t :=
    by simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul a).const_add A).const_mul c
  have hh := (Real.hasDerivAt_sqrt (mul_pos hc hA).ne').comp t hAffine
  change HasDerivAt (fun u => Real.sqrt (c*(A+a*u))) _ t at hh
  convert hh using 1
  change (a/(2*(A+a*t))) * k = (1/(2*k)) * (c*a)
  have hk2 : k^2 = c*(A+a*t) := Real.sq_sqrt (mul_pos hc hA).le
  field_simp [hk.ne', hA.ne']
  nlinarith only [congrArg (fun z => a*z) hk2]

/-- The derivative of the score at fixed return coordinates when the
variance is affine in the leverage direction. The second derivative of
the mean is allowed to be nonzero. -/
theorem hasDerivAt_conditionalGaussianScore_affine
    {μ μ₁ : ℝ → ℝ} {μ₂ c A a t r : ℝ}
    (hμ : HasDerivAt μ (μ₁ t) t) (hμ₁ : HasDerivAt μ₁ μ₂ t)
    (hc : 0 < c) (hA : 0 < A+a*t) :
    let σ := fun u => Real.sqrt (c*(A+a*u))
    let α := μ₁ t / σ t
    let β := a/(2*(A+a*t))
    let Z := (r-μ t)/σ t
    HasDerivAt (fun u => conditionalGaussianScore r (μ u) (σ u) (μ₁ u/σ u)
      (a/(2*(A+a*u))))
      ((μ₂/σ t)*Z - α^2 - 4*α*β*Z - 4*β^2*Z^2 + 2*β^2) t := by
  let σ := fun u => Real.sqrt (c*(A+a*u))
  let α := μ₁ t / σ t
  let β := a/(2*(A+a*t))
  let Z := (r-μ t)/σ t
  have hσ₀ : 0 < σ t := Real.sqrt_pos.mpr (mul_pos hc hA)
  have hσ : HasDerivAt σ (β*σ t) t := hasDerivAt_conditionalGaussianScale_affine hc hA
  have hZ : HasDerivAt (fun u => (r-μ u)/σ u) (-α-β*Z) t :=
    hasDerivAt_gaussianCoordinate hμ hσ hσ₀
  have hAlpha : HasDerivAt (fun u => μ₁ u/σ u) (μ₂/σ t-α*β) t := by
    have hh := hμ₁.div hσ hσ₀.ne'
    convert hh using 1
    dsimp only [α]
    field_simp [hσ₀.ne']
  have hBeta : HasDerivAt (fun u => a/(2*(A+a*u))) (-2*β^2) t := by
    have hAff : HasDerivAt (fun u => 2*(A+a*u)) (2*a) t :=
      by simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul a).const_add A).const_mul (2:ℝ)
    have hh := (hasDerivAt_const t a).div hAff (mul_pos zero_lt_two hA).ne'
    convert hh using 1
    dsimp only [β]
    field_simp [hA.ne']
    ring
  have hh := (hAlpha.mul hZ).add (hBeta.mul ((hZ.pow 2).sub_const 1))
  change HasDerivAt (fun u => conditionalGaussianScore r (μ u) (σ u) (μ₁ u/σ u) (a/(2*(A+a*u))))
    ((μ₂/σ t)*Z - α^2 - 4*α*β*Z - 4*β^2*Z^2 + 2*β^2) t
  change HasDerivAt (fun u => conditionalGaussianScore r (μ u) (σ u) (μ₁ u/σ u) (a/(2*(A+a*u)))) _ t at hh
  convert hh using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, α, β, Z]
  ring

/-- The conditional Gaussian density in fixed return coordinates. -/
noncomputable def conditionalGaussianDensity (r μ σ : ℝ) : ℝ :=
  Real.exp (conditionalGaussianLogDensity r μ σ)

/-- On positive scales the conditional density is the Gaussian density
with the actual variance equal to the square of that scale. -/
theorem conditionalGaussianDensity_eq_gaussianPDFReal {r μ σ : ℝ} (hσ : 0 < σ) :
    conditionalGaussianDensity r μ σ = ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ^2)) r := by
  let c := 2*Real.pi*(σ^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hπ : 0 < 2*Real.pi := by positivity
  rw [conditionalGaussianDensity, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal _ (sq_nonneg σ)]
  have he : Real.log (Real.sqrt c) = (Real.log (2*Real.pi))/2 + Real.log σ := by
    rw [Real.log_sqrt hc.le]
    dsimp only [c]
    rw [Real.log_mul hπ.ne' (pow_ne_zero _ hσ.ne'), Real.log_pow]
    ring
  have hEq : conditionalGaussianLogDensity r μ σ =
      Real.log ((Real.sqrt c)⁻¹) - (r-μ)^2/(2*σ^2) := by
    rw [conditionalGaussianLogDensity,Real.log_inv,he]
    ring
  rw [hEq,Real.exp_sub,Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hc)), div_eq_mul_inv, ← Real.exp_neg]
  simp only [c,neg_div]

/-- The first Gaussian density derivative is the density times the score. -/
theorem hasDerivAt_conditionalGaussianDensity {μ σ : ℝ → ℝ} {μ₁ β r t : ℝ}
    (hμ : HasDerivAt μ μ₁ t) (hσ : HasDerivAt σ (β*σ t) t)
    (hσ₀ : 0 < σ t) :
    HasDerivAt (fun u => conditionalGaussianDensity r (μ u) (σ u))
      (conditionalGaussianDensity r (μ t) (σ t) *
        conditionalGaussianScore r (μ t) (σ t) (μ₁/σ t) β) t :=
  (hasDerivAt_conditionalGaussianLogDensity hμ hσ hσ₀).exp

/-- The derivative of the Gaussian density first variation combines the
squared score and its fixed-coordinate derivative. -/
theorem hasDerivAt_conditionalGaussianDensity_firstVariation_affine
    {μ μ₁ : ℝ → ℝ} {μ₂ c A a t r : ℝ}
    (hμ : HasDerivAt μ (μ₁ t) t) (hμ₁ : HasDerivAt μ₁ μ₂ t)
    (hc : 0 < c) (hA : 0 < A+a*t) :
    let σ := fun u => Real.sqrt (c*(A+a*u))
    let α := μ₁ t / σ t
    let β := a/(2*(A+a*t))
    let Z := (r-μ t)/σ t
    let score := fun u => conditionalGaussianScore r (μ u) (σ u) (μ₁ u/σ u) (a/(2*(A+a*u)))
    HasDerivAt (fun u => conditionalGaussianDensity r (μ u) (σ u) * score u)
      (conditionalGaussianDensity r (μ t) (σ t) *
        ((score t)^2 + (μ₂/σ t)*Z - α^2 - 4*α*β*Z - 4*β^2*Z^2 + 2*β^2)) t := by
  let σ := fun u => Real.sqrt (c*(A+a*u))
  have hσ := hasDerivAt_conditionalGaussianScale_affine hc hA
  have hσ₀ : 0 < σ t := Real.sqrt_pos.mpr (mul_pos hc hA)
  have hD := hasDerivAt_conditionalGaussianDensity (r := r) hμ hσ hσ₀
  have hS := hasDerivAt_conditionalGaussianScore_affine (r := r) hμ hμ₁ hc hA
  dsimp only at hS ⊢
  convert hD.mul hS using 1
  ring

private theorem standardNormal_integrable_pow (n : ℕ) :
    Integrable (fun z : ℝ => z^n) (gaussianReal 0 1) := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := id) (μ := gaussianReal 0 1) (v := 0) (by simp) n
  simpa only [zero_mul,Real.exp_zero,mul_one,id_eq] using h

/-- The first four moments of the standard normal law, derived from its
moment-generating function. -/
theorem standardNormal_score_moments :
    (∫ z, z ∂gaussianReal 0 1) = 0 ∧
    (∫ z, z^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ z, z^3 ∂gaussianReal 0 1) = 0 ∧
    (∫ z, z^4 ∂gaussianReal 0 1) = 3 := by
  let G := fun t : ℝ => Real.exp (t^2/2)
  have he (n : ℕ) : (∫ z, z^n ∂gaussianReal 0 1) = iteratedDeriv n G 0 := by
    let X := fun z : ℝ => z
    have he : mgf X (gaussianReal 0 1) = G := by
      simpa [X,G] using (mgf_fun_id_gaussianReal (μ := 0) (v := 1))
    rw [← he]
    simpa only [X,Pi.pow_apply] using
      (iteratedDeriv_mgf_zero (X := X) (μ := gaussianReal 0 1) (by simp [X]) n).symm
  have hd (t : ℝ) : HasDerivAt G (t*G t) t := by
    have h := (((hasDerivAt_id t).pow 2).div_const 2).exp
    convert h using 1
    · rfl
    · change t * Real.exp (t^2/2) = Real.exp (t^2/2) * (2*t^(2-1)*1/2)
      norm_num
      ring
  have hd₁ : deriv G = fun t => t*G t := funext fun t => (hd t).deriv
  have hd₂ : deriv (fun t => t*G t) = fun t => (1+t^2)*G t := by
    funext t
    change deriv (id * G) t = _
    rw [((hasDerivAt_id t).mul (hd t)).deriv]
    simp only [id_eq]
    ring
  have hd₃ : deriv (fun t => (1+t^2)*G t) = fun t => (3*t+t^3)*G t := by
    funext t
    change deriv ((fun x => 1+(id^2 : ℝ → ℝ) x)*G) t = _
    rw [((((hasDerivAt_id t).pow 2).const_add 1).mul (hd t)).deriv]
    norm_num [Pi.pow_apply]
    ring
  have hd₄ : deriv (fun t => (3*t+t^3)*G t) = fun t => (3+6*t^2+t^4)*G t := by
    funext t
    change deriv (((fun y => 3*id y)+(id^3 : ℝ → ℝ))*G) t = _
    rw [((((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul (hd t)).deriv]
    norm_num [Pi.pow_apply]
    ring
  refine ⟨by simp,?_,?_,?_⟩
  · rw [he 2,iteratedDeriv_succ,iteratedDeriv_one,hd₁,hd₂]
    norm_num [G]
  · rw [he 3,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,hd₁,hd₂,hd₃]
    norm_num [G]
  · rw [he 4,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,hd₁,hd₂,hd₃,hd₄]
    norm_num [G]

/-- Under a standard Gaussian law the location and scale scores are
centered and have combined variance `α² + 2β²`. -/
theorem conditionalGaussianScore_standardNormal_moments (α β : ℝ) :
    let S := fun z => conditionalGaussianScore z 0 1 α β
    Integrable S (gaussianReal 0 1) ∧ Integrable (fun z => S z^2) (gaussianReal 0 1) ∧
      (∫ z, S z ∂gaussianReal 0 1) = 0 ∧
      (∫ z, S z^2 ∂gaussianReal 0 1) = α^2+2*β^2 := by
  let ν := gaussianReal 0 1
  let f₁ := fun z : ℝ => α*z+β*(z^2-1)
  let f₂ := fun z : ℝ =>
    (β^2*z^4+2*α*β*z^3)+((α^2-2*β^2)*z^2+(-2*α*β)*z)+β^2
  have h₁ : Integrable (fun z : ℝ => z) ν := by simpa using standardNormal_integrable_pow 1
  have h₂ := standardNormal_integrable_pow 2
  have h₃ := standardNormal_integrable_pow 3
  have h₄ := standardNormal_integrable_pow 4
  have hCentered : Integrable (fun z : ℝ => z^2-1) ν :=
    (h₂.sub (integrable_const 1))
  have hf₁ : Integrable f₁ ν := (h₁.const_mul α).add (hCentered.const_mul β)
  have hf₂ : Integrable f₂ ν :=
    (((h₄.const_mul (β^2)).add (h₃.const_mul (2*α*β))).add
      ((h₂.const_mul (α^2-2*β^2)).add (h₁.const_mul (-2*α*β)))).add (integrable_const _)
  have hEq : (fun z => f₁ z^2) = f₂ := by
    funext z
    dsimp only [f₁,f₂]
    ring
  have hS : (fun z => conditionalGaussianScore z 0 1 α β) = f₁ := by
    funext z
    simp [conditionalGaussianScore,f₁]
  dsimp only
  have hS₂ := congrArg (fun f : ℝ → ℝ => fun z => f z^2) hS
  change (fun z => conditionalGaussianScore z 0 1 α β ^ 2) = (fun z => f₁ z^2) at hS₂
  rw [hS₂,hEq,hS]
  obtain ⟨hm₁,hm₂,hm₃,hm₄⟩ := standardNormal_score_moments
  have hAdd {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
      (∫ z, f z+g z ∂ν) = (∫ z, f z ∂ν) + (∫ z, g z ∂ν) := integral_add hf hg
  refine ⟨hf₁,hf₂,?_,?_⟩
  · change (∫ z, α*z+β*(z^2-1) ∂ν) = 0
    rw [hAdd (h₁.const_mul α) (hCentered.const_mul β),
      integral_const_mul,integral_const_mul,integral_sub h₂ (integrable_const 1),integral_const]
    change α*(∫ z, z ∂gaussianReal 0 1) +
      β*((∫ z, z^2 ∂gaussianReal 0 1) - ν.real univ • (1:ℝ)) = 0
    rw [hm₁,hm₂]
    simp [measureReal_def]
  · let A := fun z : ℝ => β^2*z^4+2*α*β*z^3
    let B := fun z : ℝ => (α^2-2*β^2)*z^2+(-2*α*β)*z
    have hA : Integrable A ν := (h₄.const_mul (β^2)).add (h₃.const_mul (2*α*β))
    have hB : Integrable B ν := (h₂.const_mul (α^2-2*β^2)).add (h₁.const_mul (-2*α*β))
    have hAB : Integrable (fun z => A z+B z) ν := hA.add hB
    change (∫ z, (A z+B z)+β^2 ∂ν) = _
    rw [hAdd hAB (integrable_const (β^2)),hAdd hA hB]
    dsimp only [A,B]
    rw [hAdd (h₄.const_mul (β^2)) (h₃.const_mul (2*α*β)),
      hAdd (h₂.const_mul (α^2-2*β^2)) (h₁.const_mul (-2*α*β))]
    simp only [integral_const_mul,integral_const,ν,hm₂,hm₃,hm₄]
    rw [show (∫ z, (-2*α*β)*z ∂gaussianReal 0 1) = 0 by rw [integral_const_mul,hm₁,mul_zero]]
    simp [measureReal_def]
    ring

/-- The derivative of the score in a fixed return coordinate, written
as a polynomial of the standardized Gaussian coordinate. -/
noncomputable def conditionalGaussianScoreSlope (α β γ z : ℝ) : ℝ :=
  (γ-4*α*β)*z-α^2-4*β^2*z^2+2*β^2

private theorem abs_standardNormal_integral_le_one :
    Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) ∧
      (∫ z, |z| ∂gaussianReal 0 1) ≤ 1 := by
  let ν := gaussianReal 0 1
  have h₁ : Integrable (fun z : ℝ => |z|) ν := by
    simpa only [pow_one] using (standardNormal_integrable_pow 1).abs
  have h₂ : Integrable (fun z : ℝ => z^2) ν := standardNormal_integrable_pow 2
  have hI : Integrable (fun z : ℝ => (z^2+1)/2) ν :=
    (h₂.add (integrable_const 1)).div_const 2
  have hBound (z : ℝ) : |z| ≤ (z^2+1)/2 := by
    have := sq_nonneg (|z|-1)
    nlinarith only [this,sq_abs z]
  refine ⟨h₁,(integral_mono h₁ hI hBound).trans_eq ?_⟩
  have h₂' := standardNormal_score_moments.2.1
  change (∫ z : ℝ, (z^2+1)/2 ∂ν) = 1
  rw [integral_div,
    show (∫ z : ℝ, z^2+1 ∂ν) = (∫ z : ℝ, z^2 ∂ν) + ∫ _ : ℝ, (1:ℝ) ∂ν from
      integral_add h₂ (integrable_const 1)]
  norm_num [ν,h₂',measureReal_def]

/-- Integrating the absolute fixed-coordinate derivative of the
Gaussian score gives its contribution to the bound in (S). -/
theorem conditionalGaussianScoreSlope_standardNormal_bound (α β γ : ℝ) :
    Integrable (conditionalGaussianScoreSlope α β γ) (gaussianReal 0 1) ∧
    (∫ z, |conditionalGaussianScoreSlope α β γ z| ∂gaussianReal 0 1) ≤
      |γ|+α^2+4*|α*β|+6*β^2 := by
  let ν := gaussianReal 0 1
  have h₁ : Integrable (fun z : ℝ => z) ν := by simpa using standardNormal_integrable_pow 1
  have h₂ : Integrable (fun z : ℝ => z^2) ν := standardNormal_integrable_pow 2
  have hAdd {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
      (∫ z, f z+g z ∂ν) = (∫ z, f z ∂ν) + (∫ z, g z ∂ν) := integral_add hf hg
  have hI : Integrable (conditionalGaussianScoreSlope α β γ) ν :=
    (((h₁.const_mul (γ-4*α*β)).sub (integrable_const (α^2))).sub
      (h₂.const_mul (4*β^2))).add (integrable_const (2*β^2))
  obtain ⟨hAbs,hAbsBound⟩ := abs_standardNormal_integral_le_one
  let A := fun z : ℝ => (|γ|+4*|α*β|)*|z|
  let B := fun z : ℝ => (4*β^2)*z^2
  have hA : Integrable A ν := hAbs.const_mul _
  have hB : Integrable B ν := h₂.const_mul _
  have hC : Integrable (fun _ : ℝ => α^2+2*β^2) ν := integrable_const _
  have hBound (z : ℝ) : |conditionalGaussianScoreSlope α β γ z| ≤ (A z+B z)+(α^2+2*β^2) := by
    unfold conditionalGaussianScoreSlope
    have h := abs_add_le ((γ-4*α*β)*z-α^2-4*β^2*z^2) (2*β^2)
    have h' := abs_add_le ((γ-4*α*β)*z-α^2) (-(4*β^2*z^2))
    have h'' := abs_add_le ((γ-4*α*β)*z) (-(α^2))
    rw [← sub_eq_add_neg,abs_neg] at h' h''
    have hCoeff : |γ-4*α*β| ≤ |γ|+4*|α*β| := by
      have h := abs_add_le γ (-(4*(α*β)))
      rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)] at h
      simpa only [mul_assoc] using h
    have hZ := mul_le_mul_of_nonneg_right hCoeff (abs_nonneg z)
    rw [abs_mul,abs_of_nonneg (sq_nonneg α)] at h''
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*β^2*z^2)] at h'
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*β^2)] at h
    change _ ≤ ((|γ|+4*|α*β|)*|z|+(4*β^2)*z^2)+(α^2+2*β^2)
    linarith only [h,h',h'',hZ]
  refine ⟨hI,(integral_mono hI.abs ((hA.add hB).add hC) hBound).trans ?_⟩
  change (∫ z, (A z+B z)+(α^2+2*β^2) ∂ν) ≤ _
  have hAB : Integrable (fun z => A z+B z) ν := hA.add hB
  rw [hAdd hAB hC,hAdd hA hB]
  change ((∫ z, (|γ|+4*|α*β|)*|z| ∂ν) + (∫ z, (4*β^2)*z^2 ∂ν)) +
    (∫ _ : ℝ, α^2+2*β^2 ∂ν) ≤ _
  rw [integral_const_mul,integral_const_mul,integral_const]
  have hMoment : (∫ z : ℝ, z^2 ∂ν) = 1 := standardNormal_score_moments.2.1
  have hν : ν.real univ = 1 := by simp [ν,measureReal_def]
  rw [hMoment,hν,mul_one,one_smul]
  have h := mul_le_mul_of_nonneg_left hAbsBound (by positivity : 0 ≤ |γ|+4*|α*β|)
  change (|γ|+4*|α*β|)*(∫ z, |z| ∂ν) ≤ (|γ|+4*|α*β|)*1 at h
  linarith only [h]

open scoped BigOperators ProbabilityTheory in
/-- Under the product of standard normal laws, the total conditional
score has mean zero and the sum of the coordinate score variances. -/
theorem conditionalGaussianPathScore_standardNormal_moments {ι : Type*} [Fintype ι]
    (α β : ι → ℝ) :
    let ν := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let S := fun z : ι → ℝ => ∑ i, conditionalGaussianScore (z i) 0 1 (α i) (β i)
    MemLp S 2 ν ∧ (∫ z, S z ∂ν) = 0 ∧
      (∫ z, S z^2 ∂ν) = ∑ i, ((α i)^2+2*(β i)^2) := by
  let μ := fun _ : ι => gaussianReal 0 1
  let ν := Measure.pi μ
  let X := fun i z => conditionalGaussianScore z 0 1 (α i) (β i)
  let Y := fun (i : ι) (z : ι → ℝ) => X i (z i)
  let S := fun z : ι → ℝ => ∑ i, Y i z
  have hMeas (i : ι) : Measurable (X i) := by
    unfold X conditionalGaussianScore
    fun_prop
  have hMoment i := conditionalGaussianScore_standardNormal_moments (α i) (β i)
  have hX (i : ι) : MemLp (X i) 2 (μ i) :=
    (memLp_two_iff_integrable_sq (hMeas i).aestronglyMeasurable).2 (hMoment i).2.1
  have hY (i : ι) : MemLp (Y i) 2 ν :=
    (hX i).comp_measurePreserving (measurePreserving_eval μ i)
  have hS : MemLp S 2 ν := memLp_finsetSum Finset.univ fun i _ => hY i
  have hMean (i : ι) : (∫ z, Y i z ∂ν) = 0 := by
    have hMap := (measurePreserving_eval μ i).map_eq
    change (∫ z, X i (z i) ∂ν) = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hMeas i).aestronglyMeasurable,hMap]
    exact (hMoment i).2.2.1
  have hSM : (∫ z, S z ∂ν) = 0 := by
    change (∫ z, ∑ i, Y i z ∂ν) = 0
    rw [integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp only [hMean,Finset.sum_const_zero]
  have hVar : variance S ν = ∑ i, variance (X i) (μ i) := by
    have he : (∑ i, Y i) = S := by
      funext z
      simp only [S,Finset.sum_apply]
    have h := variance_sum_pi (X := X) hX
    change variance (∑ i, Y i) ν = _ at h
    simpa only [he] using h
  have hVarX (i : ι) : variance (X i) (μ i) = (α i)^2+2*(β i)^2 := by
    rw [variance_eq_integral (hMeas i).aemeasurable,(hMoment i).2.2.1]
    simpa only [sub_zero] using (hMoment i).2.2.2
  refine ⟨hS,hSM,?_⟩
  change (∫ z, S z^2 ∂ν) = _
  rw [variance_eq_integral hS.aemeasurable,hSM] at hVar
  simpa only [sub_zero,hVarX] using hVar

open scoped BigOperators in
/-- The first directional derivative of a joint conditional Gaussian
density is the product density times the sum of its fixed-return
scores. Its second derivative adds the fixed-coordinate score slopes
to the square of the total score. -/
theorem conditionalGaussianJointDensity_variations {ι : Type*} [Fintype ι]
    {μ μ₁ : ι → ℝ → ℝ} {μ₂ c A a r : ι → ℝ} {t : ℝ}
    (hμ : ∀ i, HasDerivAt (μ i) (μ₁ i t) t)
    (hμ₁ : ∀ i, HasDerivAt (μ₁ i) (μ₂ i) t)
    (hc : ∀ i, 0 < c i) (hA : ∀ i, 0 < A i+a i*t) :
    let σ := fun i u => Real.sqrt (c i*(A i+a i*u))
    let α := fun i u => μ₁ i u / σ i u
    let β := fun i u => a i/(2*(A i+a i*u))
    let S := fun u => ∑ i, conditionalGaussianScore (r i) (μ i u) (σ i u) (α i u) (β i u)
    let L := fun i => conditionalGaussianScoreSlope (α i t) (β i t) (μ₂ i/σ i t) ((r i-μ i t)/σ i t)
    let p := fun u => ∏ i, conditionalGaussianDensity (r i) (μ i u) (σ i u)
    HasDerivAt p (p t*S t) t ∧
      HasDerivAt (fun u => p u*S u) (p t*((S t)^2+∑ i, L i)) t := by
  let σ := fun i u => Real.sqrt (c i*(A i+a i*u))
  let α := fun i u => μ₁ i u / σ i u
  let β := fun i u => a i/(2*(A i+a i*u))
  let S := fun u => ∑ i, conditionalGaussianScore (r i) (μ i u) (σ i u) (α i u) (β i u)
  let L := fun i => conditionalGaussianScoreSlope (α i t) (β i t) (μ₂ i/σ i t) ((r i-μ i t)/σ i t)
  let p := fun u => ∏ i, conditionalGaussianDensity (r i) (μ i u) (σ i u)
  let ℓ := fun i u => conditionalGaussianLogDensity (r i) (μ i u) (σ i u)
  have hσ (i : ι) : 0 < σ i t := Real.sqrt_pos.mpr (mul_pos (hc i) (hA i))
  have hℓ (i : ι) : HasDerivAt (ℓ i)
      (conditionalGaussianScore (r i) (μ i t) (σ i t) (α i t) (β i t)) t :=
    hasDerivAt_conditionalGaussianLogDensity (hμ i)
      (hasDerivAt_conditionalGaussianScale_affine (hc i) (hA i)) (hσ i)
  have hLog : HasDerivAt (fun u => ∑ i, ℓ i u) (S t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hℓ i
  have hpEq : (fun u => Real.exp (∑ i, ℓ i u)) = p := by
    funext u
    rw [Real.exp_sum]
    rfl
  have hp := hLog.exp
  rw [hpEq,show Real.exp (∑ i, ℓ i t) = p t from congrFun hpEq t] at hp
  have hS (i : ι) : HasDerivAt
      (fun u => conditionalGaussianScore (r i) (μ i u) (σ i u) (α i u) (β i u)) (L i) t := by
    convert hasDerivAt_conditionalGaussianScore_affine (r := r i) (hμ i) (hμ₁ i) (hc i) (hA i) using 1
    dsimp only [L,conditionalGaussianScoreSlope,σ,α,β]
    ring
  have hSum : HasDerivAt S (∑ i, L i) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hS i
  refine ⟨hp,?_⟩
  convert hp.mul hSum using 1
  ring

open scoped BigOperators in
/-- For a standardized joint Gaussian innovation law, the absolute
second variation divided by its joint density has the integrated
bound (S). The square of the total score sums its variances. -/
theorem conditionalGaussianJointDensity_secondVariation_integral_bound
    {ι : Type*} [Fintype ι] (α β γ : ι → ℝ) :
    let ν := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let S := fun z : ι → ℝ => ∑ i, conditionalGaussianScore (z i) 0 1 (α i) (β i)
    let L := fun z : ι → ℝ => ∑ i, conditionalGaussianScoreSlope (α i) (β i) (γ i) (z i)
    Integrable (fun z => S z^2+L z) ν ∧
    (∫ z, |S z^2+L z| ∂ν) ≤ ∑ i, (2*(α i)^2+8*(β i)^2+4*|α i*β i|+|γ i|) := by
  let μ := fun _ : ι => gaussianReal 0 1
  let ν := Measure.pi μ
  let S := fun z : ι → ℝ => ∑ i, conditionalGaussianScore (z i) 0 1 (α i) (β i)
  let K := fun (i : ι) z => conditionalGaussianScoreSlope (α i) (β i) (γ i) z
  let L := fun z : ι → ℝ => ∑ i, K i (z i)
  obtain ⟨hS,_,hSM⟩ := conditionalGaussianPathScore_standardNormal_moments α β
  have hSq : Integrable (fun z => S z^2) ν :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).1 hS
  have hK (i : ι) : Integrable (K i) (μ i) :=
    (conditionalGaussianScoreSlope_standardNormal_bound (α i) (β i) (γ i)).1
  have hL₁ (i : ι) : Integrable (fun z => K i (z i)) ν := by
    have hMap := (measurePreserving_eval μ i).map_eq
    have hInt : Integrable (K i) (Measure.map (fun z => z i) ν) := by
      rw [hMap]
      exact hK i
    exact (integrable_map_measure hInt.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 hInt
  have hL : Integrable L ν := integrable_finsetSum _ fun i _ => hL₁ i
  have hR : Integrable (fun z => S z^2+L z) ν := hSq.add hL
  let M := fun z : ι → ℝ => ∑ i, |K i (z i)|
  have hM : Integrable M ν := integrable_finsetSum _ fun i _ => (hL₁ i).abs
  have hPointwise (z : ι → ℝ) : |S z^2+L z| ≤ S z^2+M z := calc
    _ ≤ |S z^2| + |L z| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
  have hDom : Integrable (fun z => S z^2+M z) ν := hSq.add hM
  have hMi (i : ι) : (∫ z : ι → ℝ, |K i (z i)| ∂ν) ≤
      |γ i|+(α i)^2+4*|α i*β i|+6*(β i)^2 := by
    have hMap := (measurePreserving_eval μ i).map_eq
    have hMeas : Measurable (fun z => |K i z|) := by
      unfold K conditionalGaussianScoreSlope
      fun_prop
    have hm : (∫ x, |K i x| ∂Measure.map (fun z => z i) ν) =
        ∫ z : ι → ℝ, |K i (z i)| ∂ν :=
      integral_map (measurable_pi_apply i).aemeasurable hMeas.aestronglyMeasurable
    rw [← hm,hMap]
    exact (conditionalGaussianScoreSlope_standardNormal_bound (α i) (β i) (γ i)).2
  refine ⟨hR,(integral_mono hR.abs hDom hPointwise).trans ?_⟩
  rw [show (∫ z, S z^2+M z ∂ν) = (∫ z, S z^2 ∂ν)+(∫ z, M z ∂ν) from integral_add hSq hM]
  change (∫ z, S z^2 ∂ν) + (∫ z, ∑ i, |K i (z i)| ∂ν) ≤ _
  rw [show (∫ z, S z^2 ∂ν) = _ from hSM,integral_finsetSum _ (fun i _ => (hL₁ i).abs)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [hMi i]

/-- The diagonal location-scale map sends independent standard
innovations to the product of the Gaussian return laws. -/
theorem conditionalGaussian_locationScale_productLaw {ι : Type*} [Fintype ι]
    (m σ : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun (z : ι → ℝ) i => m i+σ i*z i) =
      Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2))) := by
  let μ := fun _ : ι => gaussianReal 0 1
  let f := fun i z => m i+σ i*z
  have hf (i : ι) : Measurable (f i) := by
    unfold f
    fun_prop
  have hLaw (i : ι) : HasLaw (f i) (gaussianReal (m i) (Real.toNNReal ((σ i)^2))) (μ i) := by
    have h₀ : HasLaw id (gaussianReal 0 1) (μ i) := HasLaw.id
    have h := gaussianReal_const_add (gaussianReal_const_mul h₀ (σ i)) (m i)
    simpa [f,Real.toNNReal_of_nonneg (sq_nonneg (σ i))] using h
  have (i : ι) : IsProbabilityMeasure ((μ i).map (f i)) :=
    (hLaw i).map_eq.symm ▸ inferInstance
  rw [Measure.pi_map_pi (μ := μ) (f := f) fun i => (hf i).aemeasurable]
  rw [show (fun i => (μ i).map (f i)) = _ from funext fun i => (hLaw i).map_eq]

open scoped BigOperators in
/-- The bound (S) holds when the standardized scores are evaluated
under the actual product Gaussian law in fixed return coordinates. -/
theorem conditionalGaussianJointDensity_secondVariation_returnLaw_bound
    {ι : Type*} [Fintype ι] (m σ α β γ : ι → ℝ) (hσ : ∀ i, 0 < σ i) :
    let ν := Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))
    let z := fun (r : ι → ℝ) i => (r i-m i)/σ i
    let S := fun r => ∑ i, conditionalGaussianScore (z r i) 0 1 (α i) (β i)
    let L := fun r => ∑ i, conditionalGaussianScoreSlope (α i) (β i) (γ i) (z r i)
    Integrable (fun r => S r^2+L r) ν ∧
    (∫ r, |S r^2+L r| ∂ν) ≤ ∑ i, (2*(α i)^2+8*(β i)^2+4*|α i*β i|+|γ i|) := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let ν := Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))
  let f := fun (z : ι → ℝ) i => m i+σ i*z i
  let S := fun z : ι → ℝ => ∑ i, conditionalGaussianScore (z i) 0 1 (α i) (β i)
  let L := fun z : ι → ℝ => ∑ i, conditionalGaussianScoreSlope (α i) (β i) (γ i) (z i)
  let F := fun r : ι → ℝ => (S (fun i => (r i-m i)/σ i))^2+L (fun i => (r i-m i)/σ i)
  have he : μ.map f = ν := conditionalGaussian_locationScale_productLaw m σ
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hF : Measurable F := by
    unfold F S L conditionalGaussianScore conditionalGaussianScoreSlope
    fun_prop
  have hComp (z : ι → ℝ) : F (f z) = S z^2+L z := by
    have hZ : (fun i => (f z i-m i)/σ i) = z := by
      funext i
      unfold f
      field_simp [(hσ i).ne']
      ring
    simp only [F,hZ]
  obtain ⟨hI,hBound⟩ := conditionalGaussianJointDensity_secondVariation_integral_bound α β γ
  have hI' : Integrable (fun z => F (f z)) μ := by
    simpa only [hComp] using hI
  change Integrable F ν ∧ (∫ r, |F r| ∂ν) ≤ _
  rw [← he]
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hf.aemeasurable).2 hI',?_⟩
  have hm : (∫ r, |F r| ∂μ.map f) = ∫ z, |F (f z)| ∂μ :=
    integral_map hf.aemeasurable (continuous_abs.measurable.comp hF).aestronglyMeasurable
  rw [hm]
  simpa only [hComp] using hBound

end DufetelleMath.MathematicalFinance
