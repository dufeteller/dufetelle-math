/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Lognormal price kernels for a Gaussian Ornstein--Uhlenbeck transition. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- An affine exponential moment of two independent centered Gaussian
coordinates, including zero variances. -/
theorem integral_exp_affine_gaussian_product (v q : ℝ≥0) (a b c : ℝ) :
    (∫ z : ℝ × ℝ, Real.exp (c+a*z.1+b*z.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 q)) =
      Real.exp (c + (v : ℝ)*a^2/2 + (q : ℝ)*b^2/2) := by
  have ha : (∫ x, Real.exp (a*x) ∂gaussianReal 0 v) = Real.exp ((v : ℝ)*a^2/2) := by
    simpa only [mgf, id_eq, zero_mul, zero_add] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) a
  have hb : (∫ x, Real.exp (b*x) ∂gaussianReal 0 q) = Real.exp ((q : ℝ)*b^2/2) := by
    simpa only [mgf, id_eq, zero_mul, zero_add] using congrFun (mgf_id_gaussianReal (μ := 0) (v := q)) b
  simp_rw [Real.exp_add]
  rw [show (fun z : ℝ × ℝ => Real.exp c * Real.exp (a*z.1) * Real.exp (b*z.2)) =
    (fun z => Real.exp c * (Real.exp (a*z.1) * Real.exp (b*z.2))) from funext (fun _ => mul_assoc _ _ _),
    integral_const_mul, integral_prod_mul (fun x => Real.exp (a*x)) (fun y => Real.exp (b*y)),
    ha,hb,mul_assoc]

/-- Normalize a lognormal factor by its own log variance. -/
noncomputable def expOUNormalizedFactor (θ v y : ℝ) : ℝ := θ * Real.exp (y-v/2)

/-- The factor mean is unchanged by the OU transition, and its
half-moment kernel has the Gaussian covariance in the exponent. -/
theorem expOU_gaussianTransition_mean_and_halfMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y Z : Ω → ℝ) (v q : ℝ≥0) (w θ : ℝ)
    (hLaw : HasLaw (fun ω => (Y ω,Z ω)) ((gaussianReal 0 v).prod (gaussianReal 0 q)) μ) :
    let V := fun ω => expOUNormalizedFactor θ (w^2*v+q) (w*Y ω+Z ω)
    (∫ ω, V ω ∂μ) = θ ∧
      (∫ ω, expOUNormalizedFactor θ v (Y ω) * V ω ∂μ)/2 =
        θ^2/2 * Real.exp ((v : ℝ)*w) := by
  let G := fun z : ℝ × ℝ => expOUNormalizedFactor θ (w^2*v+q) (w*z.1+z.2)
  let F := fun z : ℝ × ℝ => expOUNormalizedFactor θ v z.1 * G z
  have hG : Measurable G := by dsimp only [G,expOUNormalizedFactor]; fun_prop
  have hF : Measurable F := by dsimp only [F,G,expOUNormalizedFactor]; fun_prop
  constructor
  · have h := hLaw.integral_comp hG.aestronglyMeasurable
    change (∫ ω, G (Y ω,Z ω) ∂μ) = θ
    simp only [Function.comp_apply] at h
    rw [h]
    have he (z : ℝ × ℝ) : G z = θ * Real.exp (-(w^2*v+q)/2 + w*z.1 + 1*z.2) := by
      unfold G expOUNormalizedFactor
      congr 2
      ring
    simp_rw [he, integral_const_mul, integral_exp_affine_gaussian_product]
    rw [show -(w^2*(v : ℝ)+(q : ℝ))/2 + (v : ℝ)*w^2/2 + (q : ℝ)*(1:ℝ)^2/2 = 0 from by ring,
      Real.exp_zero, mul_one]
  · have h := hLaw.integral_comp hF.aestronglyMeasurable
    change (∫ ω, F (Y ω,Z ω) ∂μ)/2 = _
    simp only [Function.comp_apply] at h
    rw [h]
    have he (z : ℝ × ℝ) : F z =
        θ^2 * Real.exp (-((v : ℝ)+(w^2*v+q))/2 + (1+w)*z.1 + 1*z.2) := by
      unfold F G expOUNormalizedFactor
      rw [show (θ * Real.exp (z.1-(v : ℝ)/2)) *
          (θ * Real.exp (w*z.1+z.2-(w^2*(v : ℝ)+(q : ℝ))/2)) =
          θ^2 * (Real.exp (z.1-(v : ℝ)/2) * Real.exp (w*z.1+z.2-(w^2*(v : ℝ)+(q : ℝ))/2)) from by ring]
      rw [← Real.exp_add]
      congr 2
      ring
    simp_rw [he, integral_const_mul, integral_exp_affine_gaussian_product]
    rw [show -((v : ℝ)+(w^2*v+q))/2 + (v : ℝ)*(1+w)^2/2 + (q : ℝ)*(1:ℝ)^2/2 = (v : ℝ)*w from by ring]
    ring

/-- The factor's marked first moment entering the crossed kernel. The
conditional mean of the future normalized exponential is used as the
representing integrand at the observation time. -/
theorem expOU_crossKernel_from_conditional_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (v : ℝ≥0) (w θ η ρ : ℝ) (hθ : 0 ≤ θ)
    (hLaw : HasLaw Y (gaussianReal 0 v) μ) :
    -ρ * (∫ ω, Real.sqrt (expOUNormalizedFactor θ v (Y ω)) *
      (η*w*expOUNormalizedFactor θ (w^2*v) (w*Y ω)) ∂μ) =
      -ρ*η*w*(θ*Real.sqrt θ) * Real.exp ((v : ℝ)*(w/2-1/8)) := by
  let G := fun y : ℝ => Real.sqrt (expOUNormalizedFactor θ v y) *
    (η*w*expOUNormalizedFactor θ (w^2*v) (w*y))
  have hG : Measurable G := by
    dsimp only [G,expOUNormalizedFactor]
    fun_prop
  change -ρ * (∫ ω, G (Y ω) ∂μ) = _
  have hPush := hLaw.integral_comp hG.aestronglyMeasurable
  simp only [Function.comp_apply] at hPush
  rw [hPush]
  have he (y : ℝ) : G y =
      (η*w*(θ*Real.sqrt θ)) *
        Real.exp (-(v : ℝ)/4 - w^2*(v : ℝ)/2 + (w+1/2)*y) := by
    unfold G expOUNormalizedFactor
    rw [Real.sqrt_mul hθ, ← Real.exp_half]
    rw [show Real.sqrt θ * Real.exp ((y-(v : ℝ)/2)/2) *
        (η*w*(θ * Real.exp (w*y-w^2*(v : ℝ)/2))) =
        (η*w*(θ*Real.sqrt θ)) *
          (Real.exp ((y-(v : ℝ)/2)/2) * Real.exp (w*y-w^2*(v : ℝ)/2)) from by ring,
      ← Real.exp_add]
    congr 2
    ring
  simp_rw [he, integral_const_mul, Real.exp_add]
  rw [integral_const_mul]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (w+1/2)
  simp only [mgf,id_eq,zero_mul,zero_add] at h
  rw [h, ← mul_assoc (η*w*(θ*Real.sqrt θ)), mul_assoc (η*w*(θ*Real.sqrt θ)),
    ← Real.exp_add]
  rw [show -(v : ℝ)/4-w^2*(v : ℝ)/2+(v : ℝ)*(w+1/2)^2/2 = (v : ℝ)*(w/2-1/8) from by ring]
  ring

/-- The OU log variance at the later time is the propagated earlier
variance plus the independent innovation variance. The same identity
includes the stationary initial variance. -/
theorem expOU_logVariance_transition (κ z s t : ℝ) (stationary : Bool) :
    let w := Real.exp (-κ*(t-s))
    let variance := fun u => if stationary then z else z*(1-Real.exp (-2*κ*u))
    variance t = w^2 * variance s + z*(1-w^2) := by
  dsimp only
  cases stationary <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · have he : Real.exp (-2*κ*t) = Real.exp (-κ*(t-s))^2 * Real.exp (-2*κ*s) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  · ring

private theorem integrable_exp_affine_gaussian_product (v q : ℝ≥0) (a b c : ℝ) :
    Integrable (fun z : ℝ × ℝ => Real.exp (c+a*z.1+b*z.2))
      ((gaussianReal 0 v).prod (gaussianReal 0 q)) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) a).mul_prod
    (integrable_exp_mul_gaussianReal (μ := 0) (v := q) b)
  refine (h.const_mul (Real.exp c)).congr (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Real.exp_add, Real.exp_add, mul_assoc]

/-- The conditional future OU factor mean is the exponential of the
regressed log factor with its own mean correction. The log innovation
is independent of the past sigma algebra. -/
theorem condExp_expOU_gaussianTransition
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (Y Z : Ω → ℝ) (hY : StronglyMeasurable[m] Y) (hZ : @Measurable Ω ℝ mΩ inferInstance Z)
    (v q : ℝ≥0) (w θ : ℝ)
    (hLaw : HasLaw (fun ω => (Y ω,Z ω)) ((gaussianReal 0 v).prod (gaussianReal 0 q)) μ)
    (hIndep : Indep (MeasurableSpace.comap Z (inferInstance : MeasurableSpace ℝ)) m μ) :
    condExp (m₀ := mΩ) m μ (fun ω => expOUNormalizedFactor θ (w^2*v+q) (w*Y ω+Z ω)) =ᵐ[μ]
      fun ω => expOUNormalizedFactor θ (w^2*v) (w*Y ω) := by
  let mZ : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  let c : ℝ := -(w^2*(v : ℝ)+(q : ℝ))/2
  let A := fun ω => θ * Real.exp (c+w*Y ω)
  let B := fun ω => Real.exp (Z ω)
  have he (ω : Ω) : expOUNormalizedFactor θ (w^2*v+q) (w*Y ω+Z ω) = A ω * B ω := by
    unfold expOUNormalizedFactor A B c
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hAm : StronglyMeasurable[m] A := by
    exact (Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.add (hY.const_mul w))).const_mul _
  have hBpast : StronglyMeasurable[mZ] B :=
    (Real.continuous_exp.measurable.comp (comap_measurable Z)).stronglyMeasurable
  have hLawZ : HasLaw Z (gaussianReal 0 q) μ := by
    have hSnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 q)
        ((gaussianReal 0 v).prod (gaussianReal 0 q)) :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    exact hSnd.fun_comp hLaw
  have hB : Integrable B μ := by
    have hh := hLawZ.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := q) 1)
    simpa only [Function.comp_def, one_mul, B] using hh
  have hI : Integrable (A * B) μ := by
    have hh := hLaw.integrable_comp ((integrable_exp_affine_gaussian_product v q w 1 c).const_mul θ)
    refine hh.congr (ae_of_all _ fun ω => ?_)
    change θ * Real.exp (c+w*Y ω+1*Z ω) = A ω * B ω
    rw [one_mul, Real.exp_add]
    exact (mul_assoc _ _ _).symm
  have hExpB : (∫ ω, B ω ∂μ) = Real.exp ((q : ℝ)/2) := by
    have hPush := hLawZ.integral_comp Real.continuous_exp.aestronglyMeasurable
    change (∫ ω, B ω ∂μ) = ∫ y, Real.exp y ∂gaussianReal 0 q at hPush
    rw [hPush]
    have hh := congrFun (mgf_id_gaussianReal (μ := 0) (v := q)) 1
    simpa only [mgf,id_eq,one_mul,one_pow,mul_one,zero_mul,zero_add] using hh
  have hleZ : mZ ≤ mΩ := hZ.comap_le
  have hCE : condExp (m₀ := mΩ) m μ B =ᵐ[μ] fun _ => Real.exp ((q : ℝ)/2) := by
    have hh := condExp_indep_eq (μ := μ) (m₁ := mZ) (m₂ := m) (f := B) hleZ hm hBpast hIndep
    exact hh.trans (ae_of_all _ fun _ => hExpB)
  have hf : (fun ω => expOUNormalizedFactor θ (w^2*v+q) (w*Y ω+Z ω)) = A*B := funext he
  rw [hf]
  refine (condExp_mul_of_stronglyMeasurable_left (m := m) hAm hI hB).trans ?_
  filter_upwards [hCE] with ω hω
  change A ω * (condExp (m₀ := mΩ) m μ B) ω = _
  rw [hω]
  unfold A c expOUNormalizedFactor
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The state derivative of the conditional OU factor mean is its
decay weight times the conditional mean. -/
theorem hasDerivAt_expOU_conditionalMean (v : ℝ≥0) (w θ y : ℝ) :
    HasDerivAt (fun x => expOUNormalizedFactor θ (w^2*v) (w*x))
      (w * expOUNormalizedFactor θ (w^2*v) (w*y)) y := by
  have h := ((Real.hasDerivAt_exp (w*y-(w^2*v)/2)).comp y
    (((hasDerivAt_id y).const_mul w).sub_const ((w^2*v)/2))).const_mul θ
  change HasDerivAt
    (fun x => expOUNormalizedFactor θ (w^2*v) (w*x))
    (θ * (Real.exp (w*y-(w^2*v)/2) * (w * 1))) y at h
  convert h using 1
  unfold expOUNormalizedFactor
  ring

/-- Substitution of the OU transition variances gives the two price
kernels at their observation times, for either a point start or a
stationary start. -/
theorem expOU_priceKernels_at_times {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y Z : Ω → ℝ) (v q : ℝ≥0)
    (κ z s t θ η ρ : ℝ) (stationary : Bool) (hθ : 0 ≤ θ)
    (hLaw : HasLaw (fun ω => (Y ω,Z ω)) ((gaussianReal 0 v).prod (gaussianReal 0 q)) μ)
    (hVar : (v : ℝ) = z*(1-(if stationary then 0 else Real.exp (-2*κ*s))))
    (hInnovation : (q : ℝ) = z*(1-(Real.exp (-κ*(t-s)))^2)) :
    let w := Real.exp (-κ*(t-s))
    let σ := z*(1-(if stationary then 0 else Real.exp (-2*κ*t)))
    let V := fun ω => expOUNormalizedFactor θ σ (w*Y ω+Z ω)
    (∫ ω, V ω ∂μ) = θ ∧
      (∫ ω, expOUNormalizedFactor θ v (Y ω) * V ω ∂μ)/2 =
        θ^2/2 * Real.exp ((v : ℝ)*w) ∧
      -ρ * (∫ ω, Real.sqrt (expOUNormalizedFactor θ v (Y ω)) *
        (η*w*expOUNormalizedFactor θ (w^2*v) (w*Y ω)) ∂μ) =
        -ρ*η*w*(θ*Real.sqrt θ) * Real.exp ((v : ℝ)*(w/2-1/8)) := by
  let w := Real.exp (-κ*(t-s))
  have hVarT : z*(1-(if stationary then 0 else Real.exp (-2*κ*t))) = w^2*v+q := by
    rw [hVar,hInnovation]
    cases stationary with
    | false =>
      simpa only [w, Bool.false_eq_true, ite_false] using expOU_logVariance_transition κ z s t false
    | true => simp only [ite_true, sub_zero, mul_one]; ring
  have hLawY : HasLaw Y (gaussianReal 0 v) μ := by
    have hFst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 v)
        ((gaussianReal 0 v).prod (gaussianReal 0 q)) :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    exact hFst.fun_comp hLaw
  dsimp only
  rw [hVarT]
  obtain ⟨hm,hB⟩ := expOU_gaussianTransition_mean_and_halfMoment μ Y Z v q w θ hLaw
  exact ⟨hm,hB,expOU_crossKernel_from_conditional_mean μ Y v w θ η ρ hθ hLawY⟩

end DufetelleMath.MathematicalFinance
