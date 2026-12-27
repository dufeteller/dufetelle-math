/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarGaussianVarianceDerivative
import DufetelleMath.MathematicalFinance.PointStartGaussianScore
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The prescribed equal mixture of two lognormal price marginals in §26. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace DufetelleMath.MathematicalFinance

open LSV

/-- The log-price density of a lognormal marginal with total variance `A`. -/
noncomputable def prescribedLognormalDensity (x₀ A x : ℝ) : ℝ :=
  gaussianPDFReal (x₀-A/2) A.toNNReal x

/-- The equally weighted mixture of the two log-price marginals. -/
noncomputable def prescribedLognormalMixtureDensity (x₀ A B x : ℝ) : ℝ :=
  (prescribedLognormalDensity x₀ A x + prescribedLognormalDensity x₀ B x)/2

/-- The prescribed local variance is the weighted sum of the two component
levels, with weights equal to the conditional mixture probabilities. -/
noncomputable def prescribedLognormalMixtureVariance (x₀ A B a b x : ℝ) : ℝ :=
  (a*prescribedLognormalDensity x₀ A x + b*prescribedLognormalDensity x₀ B x) /
    (prescribedLognormalDensity x₀ A x + prescribedLognormalDensity x₀ B x)

private theorem prescribedLognormalDensity_pos (x₀ x : ℝ) {A : ℝ} (hA : 0 < A) :
    0 < prescribedLognormalDensity x₀ A x :=
  gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hA).ne'

private theorem prescribedLognormalDensity_reflect (x₀ A x : ℝ) (hA : 0 ≤ A) :
    scalarBackwardGaussian A (-x) (-x₀) = prescribedLognormalDensity x₀ A x := by
  rw [scalarBackwardGaussian_eq_pdf A (-x) (-x₀) hA]
  unfold prescribedLognormalDensity
  simp only [gaussianPDFReal_def]
  congr 3
  ring

/-- Differentiation in total variance gives the forward log-price generator,
with the plus sign on the first spatial derivative. -/
theorem prescribedLognormalDensity_hasDerivAt_variance (x₀ x : ℝ) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun z => prescribedLognormalDensity x₀ z x)
      ((scalarGaussianSecond (x₀-A/2) A x+scalarGaussianFirst (x₀-A/2) A x)/2) A := by
  have hb := scalarBackwardGaussian_hasDerivAt_variance A (-x) (-x₀) hA
  have he : ((-x-(-x₀))^2/(2*A^2)-1/(2*A)-1/8)*scalarBackwardGaussian A (-x) (-x₀) =
      (scalarGaussianSecond (x₀-A/2) A x+scalarGaussianFirst (x₀-A/2) A x)/2 := by
    rw [prescribedLognormalDensity_reflect x₀ A x hA.le]
    unfold scalarGaussianFirst scalarGaussianSecond prescribedLognormalDensity
    field_simp
    ring
  rw [← he]
  apply hb.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hA] with z hz
  exact (prescribedLognormalDensity_reflect x₀ z x hz.le).symm

/-- The product of the mixture density with its local variance is exactly
the equal mixture of the two component variance fluxes. -/
theorem prescribedLognormalMixture_flux (x₀ a b x : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    prescribedLognormalMixtureVariance x₀ A B a b x * prescribedLognormalMixtureDensity x₀ A B x =
      (a*prescribedLognormalDensity x₀ A x + b*prescribedLognormalDensity x₀ B x)/2 := by
  unfold prescribedLognormalMixtureVariance prescribedLognormalMixtureDensity
  have h := add_pos (prescribedLognormalDensity_pos x₀ x hA) (prescribedLognormalDensity_pos x₀ x hB)
  field_simp

/-- The prescribed mixture solves the scalar forward equation at every
instant where the two accumulated variances are positive and differentiable. -/
theorem prescribedLognormalMixture_hasDerivAt_forward (x₀ x t a b : ℝ) (A B : ℝ → ℝ)
    (hA : 0 < A t) (hB : 0 < B t) (hAt : HasDerivAt A a t) (hBt : HasDerivAt B b t) :
    let flux := fun y => prescribedLognormalMixtureVariance x₀ (A t) (B t) a b y *
      prescribedLognormalMixtureDensity x₀ (A t) (B t) y
    HasDerivAt (fun s => prescribedLognormalMixtureDensity x₀ (A s) (B s) x)
      ((deriv (deriv flux) x + deriv flux x)/2) t := by
  intro flux
  let Ap := A t
  let Bp := B t
  have hf : flux = fun y => (a*prescribedLognormalDensity x₀ Ap y + b*prescribedLognormalDensity x₀ Bp y)/2 :=
    funext (fun y => prescribedLognormalMixture_flux x₀ a b y hA hB)
  have h₁ : deriv flux = fun y =>
      (a*scalarGaussianFirst (x₀-Ap/2) Ap y + b*scalarGaussianFirst (x₀-Bp/2) Bp y)/2 := by
    rw [hf]
    funext y
    exact ((((scalarGaussian_hasDerivAt (x₀-Ap/2) Ap y hA).const_mul a).add
       ((scalarGaussian_hasDerivAt (x₀-Bp/2) Bp y hB).const_mul b)).div_const 2).deriv
  have h₂ : deriv (deriv flux) x =
      (a*scalarGaussianSecond (x₀-Ap/2) Ap x + b*scalarGaussianSecond (x₀-Bp/2) Bp x)/2 := by
    rw [h₁]
    exact ((((scalarGaussianFirst_hasDerivAt (x₀-Ap/2) Ap x hA).const_mul a).add
       ((scalarGaussianFirst_hasDerivAt (x₀-Bp/2) Bp x hB).const_mul b)).div_const 2).deriv
  have ha := (prescribedLognormalDensity_hasDerivAt_variance x₀ x hA).comp t hAt
  have hb := (prescribedLognormalDensity_hasDerivAt_variance x₀ x hB).comp t hBt
  have h := (ha.add hb).div_const 2
  rw [h₂,h₁]
  convert h using 1
  · funext s
    simp only [prescribedLognormalMixtureDensity,Pi.add_apply,Function.comp_apply]
  · dsimp only [Ap,Bp]
    ring

/-- The local variance remains between the two levels, even when their
mixture weights approach zero in the tails. -/
theorem prescribedLognormalMixtureVariance_mem_Icc (x₀ a b x : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hba : b ≤ a) :
    prescribedLognormalMixtureVariance x₀ A B a b x ∈ Icc b a := by
  let p := prescribedLognormalDensity x₀ A x
  let q := prescribedLognormalDensity x₀ B x
  have hp : 0 < p := prescribedLognormalDensity_pos x₀ x hA
  have hq : 0 < q := prescribedLognormalDensity_pos x₀ x hB
  change b ≤ (a*p+b*q)/(p+q) ∧ (a*p+b*q)/(p+q) ≤ a
  rw [le_div_iff₀ (add_pos hp hq),div_le_iff₀ (add_pos hp hq)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hba hp.le]
  · nlinarith only [mul_le_mul_of_nonneg_right hba hq.le]

/-- Popoviciu's bound gives precisely the local variance dispersion budget
used in the squared-return calendar. -/
theorem variance_prescribedLognormalMixtureVariance_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x₀ : ℝ) {A B c d : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Var[prescribedLognormalMixtureVariance x₀ A B (c*(1+d)) (c*(1-d)); μ] ≤ (c*d)^2 := by
  have hb : c*(1-d) ≤ c*(1+d) := mul_le_mul_of_nonneg_left (by linarith) hc
  have hf (a : ℝ) : Measurable (prescribedLognormalDensity x₀ a) := measurable_gaussianPDFReal _ _
  have hm : Measurable (prescribedLognormalMixtureVariance x₀ A B (c*(1+d)) (c*(1-d))) :=
    (((hf A).const_mul _).add ((hf B).const_mul _)).div ((hf A).add (hf B))
  refine (variance_le_sq_of_bounded
    (ae_of_all _ fun x => prescribedLognormalMixtureVariance_mem_Icc x₀ _ _ x hA hB hb) hm.aemeasurable).trans_eq ?_
  ring

/-- The mixture law includes point starts when a component has zero
accumulated variance. -/
noncomputable def prescribedLognormalMixtureLaw (x₀ A B : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (gaussianReal (x₀-A/2) A.toNNReal + gaussianReal (x₀-B/2) B.toNNReal)

instance prescribedLognormalMixtureLaw_probability (x₀ A B : ℝ) :
    IsProbabilityMeasure (prescribedLognormalMixtureLaw x₀ A B) where
  measure_univ := by
    simp only [prescribedLognormalMixtureLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞)+1 = 2 from one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

/-- At zero accumulated variance the mixture starts at the prescribed point. -/
theorem prescribedLognormalMixtureLaw_zero (x₀ : ℝ) :
    prescribedLognormalMixtureLaw x₀ 0 0 = Measure.dirac x₀ := by
  simp only [prescribedLognormalMixtureLaw, zero_div, sub_zero, Real.toNNReal_zero, gaussianReal_zero_var]
  rw [← two_smul ℝ≥0∞ (Measure.dirac x₀), smul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), one_smul]

/-- At positive variance the prescribed mixture measure has the exact
mixture density used by the local forward equation. -/
theorem prescribedLognormalMixtureLaw_eq_withDensity (x₀ : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    prescribedLognormalMixtureLaw x₀ A B =
      volume.withDensity (fun x => ENNReal.ofReal (prescribedLognormalMixtureDensity x₀ A B x)) := by
  let p := gaussianPDF (x₀-A/2) A.toNNReal
  let q := gaussianPDF (x₀-B/2) B.toNNReal
  have hp : Measurable p := measurable_gaussianPDF ..
  have hq : Measurable q := measurable_gaussianPDF ..
  unfold prescribedLognormalMixtureLaw
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hA).ne',
    gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hB).ne']
  change (2 : ℝ≥0∞)⁻¹ • (volume.withDensity p + volume.withDensity q) = _
  rw [← withDensity_add_left hp, ← withDensity_smul _ (hp.add hq)]
  congr 1
  funext x
  have hpx := (prescribedLognormalDensity_pos x₀ x hA).le
  have hqx := (prescribedLognormalDensity_pos x₀ x hB).le
  change (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (prescribedLognormalDensity x₀ A x) +
    ENNReal.ofReal (prescribedLognormalDensity x₀ B x)) = _
  rw [← ENNReal.ofReal_add hpx hqx, prescribedLognormalMixtureDensity, div_eq_inv_mul,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (2:ℝ)⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The average local variance under the prescribed price mixture is
exactly the average of the two scalar variance levels. -/
theorem integral_prescribedLognormalMixtureVariance (x₀ a b : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    (∫ x, prescribedLognormalMixtureVariance x₀ A B a b x ∂prescribedLognormalMixtureLaw x₀ A B) =
      (a+b)/2 := by
  let D := prescribedLognormalMixtureDensity x₀ A B
  let W := prescribedLognormalMixtureVariance x₀ A B a b
  have hD : Measurable D := by
    exact ((measurable_gaussianPDFReal _ _).add (measurable_gaussianPDFReal _ _)).div_const 2
  have hpos (x : ℝ) : 0 ≤ D x := by
    exact div_nonneg (add_nonneg (prescribedLognormalDensity_pos x₀ x hA).le
      (prescribedLognormalDensity_pos x₀ x hB).le) zero_le_two
  rw [prescribedLognormalMixtureLaw_eq_withDensity x₀ hA hB,
    integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) W]
  have he (x : ℝ) : (ENNReal.ofReal (D x)).toReal • W x =
      (a*prescribedLognormalDensity x₀ A x + b*prescribedLognormalDensity x₀ B x)/2 := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hpos x), mul_comm]
    exact prescribedLognormalMixture_flux x₀ a b x hA hB
  simp_rw [he]
  have ha : Integrable (prescribedLognormalDensity x₀ A) := integrable_gaussianPDFReal ..
  have hb : Integrable (prescribedLognormalDensity x₀ B) := integrable_gaussianPDFReal ..
  rw [integral_div,
    integral_add (f := fun x => a*prescribedLognormalDensity x₀ A x)
      (g := fun x => b*prescribedLognormalDensity x₀ B x) (ha.const_mul _) (hb.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold prescribedLognormalDensity
  rw [integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr hA).ne',
    integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr hB).ne', mul_one,mul_one]

/-- The forward component contributes a logistic weight whose log odds
are affine in the square of the centered log price. -/
theorem prescribedLognormalMixture_weight_eq_logistic (x₀ x : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    prescribedLognormalDensity x₀ A x /
        (prescribedLognormalDensity x₀ A x + prescribedLognormalDensity x₀ B x) =
      (1 + Real.exp (-(Real.log (B/A)/2+(B-A)/8+(1/(2*B)-1/(2*A))*(x-x₀)^2)))⁻¹ := by
  let p := prescribedLognormalDensity x₀ A x
  let q := prescribedLognormalDensity x₀ B x
  have hp : 0 < p := prescribedLognormalDensity_pos x₀ x hA
  have hq : 0 < q := prescribedLognormalDensity_pos x₀ x hB
  have hL (L : ℝ) (hL : 0 < L) : Real.log (prescribedLognormalDensity x₀ L x) =
      -Real.log (2*Real.pi*L)/2-(x-x₀)^2/(2*L)-(x-x₀)/2-L/8 := by
    have h := log_pointStartGaussianDensity x₀ 1 x L hL (by norm_num)
    change Real.log (pointStartGaussianDensity x₀ L 1 x) =
      -Real.log ((2*Real.pi*1)*L)/2 - ((x-x₀)^2/(2*1))*L⁻¹ - (x-x₀)/2 - L*1/8 at h
    simpa only [pointStartGaussianDensity, prescribedLognormalDensity, mul_one,
      div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm L⁻¹] using h
  have hlog : Real.log p - Real.log q =
      Real.log (B/A)/2 + (B-A)/8 + (1/(2*B)-1/(2*A))*(x-x₀)^2 := by
    change Real.log (prescribedLognormalDensity x₀ A x) - Real.log (prescribedLognormalDensity x₀ B x) = _
    rw [hL A hA,hL B hB, Real.log_div hB.ne' hA.ne', Real.log_mul (by positivity) hA.ne',
      Real.log_mul (by positivity) hB.ne']
    ring
  change p/(p+q) = _
  rw [← hlog, neg_sub, ← Real.log_div hq.ne' hp.ne', Real.exp_log (div_pos hq hp)]
  have h : p+q ≠ 0 := (add_pos hp hq).ne'
  field_simp

end DufetelleMath.MathematicalFinance
