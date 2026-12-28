/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.StoppedInversePowerExit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Perturbed CIR coefficients, the relative fibre flux and a lower-exit test. -/

open MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A quantitative neighborhood of a strictly Feller CIR parameter
keeps the same strictly positive margin for bounded multiplicative
diffusion changes and the permitted additive drift change. -/
theorem exists_perturbedCIR_feller_budget {κ θ ξ : ℝ}
    (hκ : 0 < κ) (hf : ξ^2 < 2*κ*θ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      let A := κ*θ-ε
      let B := κ+ε
      0 < A ∧ 0 < B ∧ ξ^2*(1+ε)^2+(2*κ*θ-ξ^2)/2 ≤ 2*A ∧
      ∀ y eb es ev : ℝ, 0 ≤ y → |eb| ≤ ε → |es| ≤ ε → |ev| ≤ ε →
        A-B*y ≤ κ*(θ-y)+(1+y)*eb ∧
        (ξ*Real.sqrt y*(1+es))^2 ≤ ξ^2*(1+ε)^2*y ∧
        (1-ε)*y ≤ y*(1+ev) ∧ y*(1+ev) ≤ (1+ε)*y := by
  let g := 2*κ*θ-ξ^2
  have hg : 0 < g := sub_pos.mpr hf
  let ε := min (1/2) (g/(2*(2+3*ξ^2)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hg (by positivity))
  have hε₁ : ε ≤ 1/2 := min_le_left _ _
  have hSmall : ε*(2+3*ξ^2) ≤ g/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(2+3*ξ^2) by positivity)).1 (min_le_right (1/2) (g/(2*(2+3*ξ^2))))
    change ε*(2*(2+3*ξ^2)) ≤ g at h
    linarith only [h]
  have hsq : (1+ε)^2 ≤ 1+3*ε := by
    have h := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith only [hε₁]) hε.le
    nlinarith only [h]
  have hSq := mul_le_mul_of_nonneg_left hsq (sq_nonneg ξ)
  have hMargin : ξ^2*(1+ε)^2+g/2 ≤ 2*(κ*θ-ε) := by
    dsimp only [g] at hSmall ⊢
    nlinarith only [hSq,hSmall]
  have hPos : 0 < κ*θ-ε :=
    by linarith only [hMargin,show 0 ≤ ξ^2*(1+ε)^2 by positivity,hg]
  refine ⟨ε,hε,hε₁,hPos,by positivity,hMargin,fun y eb es ev hy hb hs hv => ?_⟩
  have hS : 0 ≤ 1+es := by
    have h := (abs_le.mp hs).1
    linarith only [h,hε₁]
  have hSqS : (1+es)^2 ≤ (1+ε)^2 :=
    pow_le_pow_left₀ hS (by linarith only [(abs_le.mp hs).2]) 2
  refine ⟨?_,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (show 0 ≤ 1+y by positivity)
    linarith only [h]
  · rw [mul_pow,mul_pow,Real.sq_sqrt hy]
    nlinarith only [mul_le_mul_of_nonneg_left hSqS (show 0 ≤ ξ^2*y by positivity)]
  · exact (mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hv).1]) hy).trans_eq (mul_comm _ _)
  · rw [mul_comm y]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hv).2]) hy

/-- A drift minorant and a square-root diffusion majorant give
the inverse-power Lyapunov generator bound with the exact Feller
exponent range. -/
theorem cirBoundary_inversePower_generator_le
    {A B v y b p q : ℝ} (hy : 0 < y) (hp : 0 < p)
    (hb : A-B*y ≤ b) (hq : q ≤ v*y) (hF : (p+1)*v ≤ 2*A) :
    b*deriv (fun z : ℝ => z^(-p)) y +
      q/2*deriv (deriv (fun z : ℝ => z^(-p))) y ≤ p*B*y^(-p) := by
  have hD {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun z : ℝ => z^(-p)) ((-p)*x^(-p-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hD₂ : HasDerivAt (deriv (fun z : ℝ => z^(-p))) ((-p)*((-p-1)*y^(-p-1-1))) y := by
    refine ((Real.hasDerivAt_rpow_const (p := -p-1) (Or.inl hy.ne')).const_mul (-p)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with x hx
    exact (hD hx).deriv
  have hShift : y^(-p) = y^(-p-1-1)*y^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hy]
    congr 1
    push_cast
    ring
  have hShift₁ : y^(-p-1) = y^(-p-1-1)*y := by
    rw [show y^(-p-1-1)*y = y^(-p-1-1)*y^(1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hy]
    congr 1
    ring
  have hLin : -b*y+(p+1)*q/2 ≤ B*y^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hb hy.le
    have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ p+1 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hF hy.le
    nlinarith only [h₁,h₂,h₃]
  rw [(hD hy).deriv,hD₂.deriv,hShift,hShift₁]
  calc
    _ = (p*y^(-p-1-1))*(-b*y+(p+1)*q/2) := by ring
    _ ≤ (p*y^(-p-1-1))*(B*y^2) :=
      mul_le_mul_of_nonneg_left hLin (mul_nonneg hp.le (Real.rpow_nonneg hy.le _))
    _ = _ := by ring

/-- Differentiating a gamma-weighted diffusion perturbation gives
the three drift terms and the derivative term of the factor flux.
The displayed normalization divides by the positive gamma density. -/
theorem perturbedCIR_normalizedFactorFlux
    (π J f : ℝ → ℝ) (ν rate y eb : ℝ) (hy : 0 < y) (hπ : 0 < π y)
    (hπD : HasDerivAt π (((ν-1)/y-rate)*π y) y)
    (hJ : DifferentiableAt ℝ J y) (hf : DifferentiableAt ℝ f y) :
    (deriv (fun z => z*π z*J z*f z) y/2-(1+y)*eb*π y*f y)/π y =
      y*J y*deriv f y/2+
      ((ν-rate*y)*J y/2+y*deriv J y/2-(1+y)*eb)*f y := by
  change (deriv ((id : ℝ → ℝ)*π*J*f) y/2 - (1+y)*eb*π y*f y)/π y = _
  rw [(((hasDerivAt_id y).mul hπD).mul hJ.hasDerivAt |>.mul hf.hasDerivAt).deriv]
  simp only [Pi.mul_apply,id_eq]
  field_simp [hy.ne',hπ.ne']
  ring

/-- The relative perturbed variance denominator retains the fixed
normalization and adds just the marked fibre mean of the perturbation.
Its displacement is controlled by the original denominator with the
same relative multiplier bound. -/
theorem perturbedCIR_fibreDenominator_budget
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (m u e : Y → ℝ)
    (hm : Integrable m μ) (hu : Integrable (fun y => m y*u y) μ)
    (he : AEStronglyMeasurable e μ)
    (hMass : (∫ y, m y ∂μ) = 1)
    (h₀ : ∀ᵐ y ∂μ, 0 ≤ m y*(1+u y))
    {δ : ℝ} (hδ : ∀ᵐ y ∂μ, |e y| ≤ δ) :
    let d := 1+∫ y, m y*u y ∂μ
    let dE := ∫ y, m y*(1+e y)*(1+u y) ∂μ
    Integrable (fun y => m y*(1+e y)*(1+u y)) μ ∧
      dE = d+∫ y, m y*e y*(1+u y) ∂μ ∧
      |dE-d| ≤ δ*d := by
  intro d dE
  let f := fun y => m y*(1+u y)
  let g := fun y => m y*e y*(1+u y)
  have hf : Integrable f μ := (hm.add hu).congr (ae_of_all _ fun y => by
    change m y + m y*u y = m y*(1+u y)
    ring)
  have hf₀ : ∀ᵐ y ∂μ, 0 ≤ f y := h₀
  have hgM : AEStronglyMeasurable g μ := by
    have h := hf.aestronglyMeasurable.mul he
    exact h.congr (ae_of_all _ fun y => by change f y*e y = g y; dsimp only [f,g]; ring)
  have hDom : ∀ᵐ y ∂μ, |g y| ≤ δ*f y := by
    filter_upwards [hf₀,hδ] with y hy hye
    rw [show g y = f y*e y by dsimp only [f,g]; ring,abs_mul,abs_of_nonneg hy,mul_comm]
    exact mul_le_mul_of_nonneg_right hye hy
  have hg : Integrable g μ :=
    (hf.const_mul δ).mono' hgM (by simpa only [Real.norm_eq_abs] using hDom)
  have hTotal : Integrable (fun y => m y*(1+e y)*(1+u y)) μ :=
    (hf.add hg).congr (ae_of_all _ fun y => by
      change f y+g y = m y*(1+e y)*(1+u y)
      dsimp only [f,g]
      ring)
  have hD : (∫ y, f y ∂μ) = d := by
    simp only [f,mul_add,mul_one,integral_add hm hu,hMass,d]
  have hDE : dE = d+∫ y, g y ∂μ := by
    change (∫ y, m y*(1+e y)*(1+u y) ∂μ) = _
    have h (y : Y) : m y*(1+e y)*(1+u y) = f y+g y := by dsimp only [f,g]; ring
    simp_rw [h]
    rw [integral_add hf hg,hD]
  refine ⟨hTotal,hDE,?_⟩
  rw [hDE,add_sub_cancel_left]
  calc
    _ ≤ ∫ y, |g y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, δ*f y ∂μ := integral_mono_ae hg.abs (hf.const_mul δ) hDom
    _ = _ := by rw [integral_const_mul,hD]

/-- The crossed covariance coefficient near the CIR reference keeps
both positive square-root factors and the affine correlation factor.
It is valid also at zero reference correlation. -/
theorem perturbedCIR_cross_covariance
    {y ξ ℓ ev es ρ₀ eρ : ℝ} (hy : 0 ≤ y) (hξ : 0 ≤ ξ) (hℓ : 0 ≤ ℓ)
    (hs : 0 ≤ 1+es) :
    (ρ₀+eρ)*Real.sqrt (ℓ^2*y*(1+ev))*Real.sqrt (ξ^2*y*(1+es)^2) =
      y*ξ*ℓ*(ρ₀+eρ)*(1+es)*Real.sqrt (1+ev) := by
  rw [Real.sqrt_mul (show 0 ≤ ℓ^2*y by positivity), Real.sqrt_mul (sq_nonneg ℓ),
    Real.sqrt_mul (show 0 ≤ ξ^2*y by positivity), Real.sqrt_mul (sq_nonneg ξ),
    Real.sqrt_sq hℓ,Real.sqrt_sq hξ,Real.sqrt_sq hs]
  calc
    _ = Real.sqrt y*Real.sqrt y*(ξ*ℓ*(ρ₀+eρ)*(1+es)*Real.sqrt (1+ev)) := by ring
    _ = _ := by rw [← pow_two,Real.sq_sqrt hy]; ring

/-- The explicit time-dependent inverse-power test has nonpositive
time-plus-generator drift on every localization interval in the
strictly positive region. -/
theorem cirBoundary_exponentiallyWeighted_inversePower
    {A B v t y b p q : ℝ} (hy : 0 < y) (hp : 0 < p)
    (hb : A-B*y ≤ b) (hq : q ≤ v*y) (hF : (p+1)*v ≤ 2*A) :
    deriv (fun s : ℝ => Real.exp (-p*B*s)*y^(-p)) t +
      b*deriv (fun z : ℝ => Real.exp (-p*B*t)*z^(-p)) y +
      q/2*deriv (deriv (fun z : ℝ => Real.exp (-p*B*t)*z^(-p))) y ≤ 0 := by
  let K := Real.exp (-p*B*t)
  have hTime : HasDerivAt (fun s : ℝ => Real.exp (-p*B*s)*y^(-p))
      (K*(-p*B)*y^(-p)) t := by
    have ht := ((hasDerivAt_id t).const_mul (-p*B)).exp.mul_const (y^(-p))
    simpa only [id_eq,mul_one] using ht
  rw [hTime.deriv]
  change K*(-p*B)*y^(-p) + b*deriv (fun z : ℝ => K*z^(-p)) y +
    q/2*deriv (deriv (fun z : ℝ => K*z^(-p))) y ≤ 0
  rw [deriv_const_mul_field' K,deriv_const_mul_field K]
  have hG := cirBoundary_inversePower_generator_le hy hp hb hq hF
  have hh := mul_le_mul_of_nonneg_left hG (show 0 ≤ K from Real.exp_nonneg _)
  nlinarith only [hh]

/-- A uniform bound on the expected time-discounted stopped test
therefore suffices to exclude a lower exit in the localization limit.
The time-discount bound restores at most the factor exp(p B T). -/
theorem cirBoundary_no_lower_exit_of_discounted_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y τ : ℕ → Ω → ℝ) (ε : ℕ → ℝ) {p B T C : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (hε : ∀ n, 0 < ε n) (hεLim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hτ : ∀ n, ∀ᵐ x ∂μ, τ n x ≤ T)
    (hY : ∀ n, ∀ᵐ x ∂μ, 0 < Y n x)
    (hYM : ∀ n, AEStronglyMeasurable (fun x => (Y n x)^(-p)) μ)
    (hI : ∀ n, Integrable (fun x => Real.exp (-p*B*τ n x)*(Y n x)^(-p)) μ)
    (hC : ∀ n, (∫ x, Real.exp (-p*B*τ n x)*(Y n x)^(-p) ∂μ) ≤ C)
    (E : Set Ω) (hExit : ∀ᶠ n in Filter.atTop, ∀ᵐ x ∂μ.restrict E, Y n x ≤ ε n) :
    μ E = 0 := by
  let K := Real.exp (p*B*T)
  have hDom (n : ℕ) : ∀ᵐ x ∂μ, (Y n x)^(-p) ≤
      K*(Real.exp (-p*B*τ n x)*(Y n x)^(-p)) := by
    filter_upwards [hτ n,hY n] with x htx hy
    dsimp only [K]
    rw [← mul_assoc,← Real.exp_add]
    have hExp : 1 ≤ Real.exp (p*B*T + -p*B*τ n x) :=
      Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left htx (mul_nonneg hp.le hB)])
    exact le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) hExp
  have hIK (n : ℕ) := (hI n).const_mul K
  have hF (n : ℕ) : Integrable (fun x => (Y n x)^(-p)) μ := (hIK n).mono' (hYM n) (by
    filter_upwards [hDom n,hY n] with x hx hy
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)])
  refine DufetelleMath.Probability.measure_eq_zero_of_stopped_inverseMoment μ Y ε hp hε hεLim hY
    (C := K*C) hF (fun n => ?_) E hExit
  exact (integral_mono_ae (hF n) (hIK n) (hDom n)).trans (by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (Real.exp_nonneg _))

end DufetelleMath.MathematicalFinance
