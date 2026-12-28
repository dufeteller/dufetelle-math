/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConcentrationScaling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive rank-one density perturbations for the Heston concentration test. -/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

namespace DufetelleMath.MathematicalFinance

/-- The diagonal remainder on a centred separated perturbation at a
product reference. The quantity `B` is the change of the tilted factor
mass per unit amplitude. -/
theorem cirConcentratingDiagonalRemainder_eq {p m A b B : ℝ} (h : 0 < 1+A*B) :
    m*p*(1+A*b)/(1+A*B) - m*p - m*p*A*(b-B) = m*p*B*(B-b)*A^2/(1+A*B) := by
  field_simp
  ring

/-- A separated score preserves the price and factor marginals when its
factor and price means vanish. The tilted mass is exactly `q (1 + A B)`.
The density is expressed relative to the product of the price base measure
and the reference factor probability. -/
theorem cirConcentratingProduct_marginals_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    (q A : X → ℝ) (m b : Y → ℝ) (hq : Integrable q μ)
    (hQA : Integrable (fun x => q x*A x) μ) (hQ : (∫ x, q x ∂μ) = 1)
    (hA : (∫ x, q x*A x ∂μ) = 0) (hb : Integrable b ν) (hm : Integrable m ν)
    (hmb : Integrable (fun y => m y*b y) ν) (hB : (∫ y, b y ∂ν) = 0) (hM : (∫ y, m y ∂ν) = 1) :
    let p' := fun x y => q x*(1+A x*b y)
    let B := ∫ y, m y*b y ∂ν
    (∀ x, (∫ y, p' x y ∂ν) = q x) ∧
      (∀ y, (∫ x, p' x y ∂μ) = 1) ∧
      (∀ x, (∫ y, m y*p' x y ∂ν) = q x*(1+A x*B)) := by
  intro p' B
  refine ⟨?_,?_,?_⟩
  · intro x
    change (∫ y, q x*(1+A x*b y) ∂ν) = q x
    rw [integral_const_mul,integral_add (f := fun _ => 1) (g := fun y => A x*b y)
      (integrable_const _) (hb.const_mul _),integral_const,probReal_univ,smul_eq_mul,one_mul,
      integral_const_mul,hB,mul_zero,add_zero,mul_one]
  · intro y
    have he (x : X) : p' x y = q x+(q x*A x)*b y := by dsimp only [p']; ring
    simp_rw [he]
    rw [integral_add (f := q) (g := fun x => (q x*A x)*b y) hq (hQA.mul_const _),
      integral_mul_const,hQ,hA,zero_mul,add_zero]
  · intro x
    have he (y : Y) : m y*p' x y = q x*(m y+A x*(m y*b y)) := by dsimp only [p']; ring
    simp_rw [he]
    rw [integral_const_mul,integral_add (f := m) (g := fun y => A x*(m y*b y)) hm (hmb.const_mul _),
      integral_const_mul,hM]

/-- Uniform smallness of the product amplitude keeps the perturbed density
positive up to a fixed fraction. Zero amplitude gives the common trace. -/
theorem cirConcentratingProduct_positive_and_trace {q A b : ℝ} (hq : 0 ≤ q)
    (hScore : |A*b| ≤ 1/2) : q/2 ≤ q*(1+A*b) ∧ (A = 0 → q*(1+A*b) = q) := by
  have h : 1/2 ≤ 1+A*b := by linarith only [(abs_le.mp hScore).1]
  refine ⟨?_,?_⟩
  · simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left h hq
  · intro hA
    rw [hA,zero_mul,add_zero,mul_one]

/-- Normalizing two positive bump masses gives a signed factor profile with
zero ordinary mean and nonzero tilted mean whenever the first bump has
strictly smaller average factor than the second. -/
theorem cirConcentratingFactor_mean_and_tilt {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (m g₁ g₂ : Y → ℝ) {a b : ℝ} (hab : a < b)
    (h₁ : Integrable g₁ ν) (h₂ : Integrable g₂ ν)
    (hm₁ : Integrable (fun y => m y*g₁ y) ν) (hm₂ : Integrable (fun y => m y*g₂ y) ν)
    (hP₁ : 0 < ∫ y, g₁ y ∂ν) (hP₂ : 0 < ∫ y, g₂ y ∂ν)
    (hLowerBump : (∫ y, m y*g₁ y ∂ν) ≤ a*(∫ y, g₁ y ∂ν))
    (hUpperBump : b*(∫ y, g₂ y ∂ν) ≤ ∫ y, m y*g₂ y ∂ν) :
    let P₁ := ∫ y, g₁ y ∂ν
    let P₂ := ∫ y, g₂ y ∂ν
    let u := fun y => g₁ y/P₁-g₂ y/P₂
    (∫ y, u y ∂ν) = 0 ∧ (∫ y, m y*u y ∂ν) < 0 := by
  intro P₁ P₂ u
  constructor
  · change (∫ y, g₁ y/P₁-g₂ y/P₂ ∂ν) = 0
    rw [integral_sub (f := fun y => g₁ y/P₁) (g := fun y => g₂ y/P₂) (h₁.div_const _) (h₂.div_const _),
      integral_div,integral_div,div_self hP₁.ne',div_self hP₂.ne',sub_self]
  · have he (y : Y) : m y*u y = m y*g₁ y/P₁-m y*g₂ y/P₂ := by dsimp only [u]; ring
    simp_rw [he]
    rw [integral_sub (f := fun y => m y*g₁ y/P₁) (g := fun y => m y*g₂ y/P₂)
      (hm₁.div_const _) (hm₂.div_const _),integral_div,integral_div]
    exact sub_neg.mpr (((div_le_iff₀ hP₁).mpr hLowerBump).trans_lt
      (hab.trans_le ((le_div_iff₀ hP₂).mpr hUpperBump)))

private theorem integral_gamma_bump_pos {ν rate c : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (g : ContDiffBump c) (hSupported : g.rOut < c) : 0 < ∫ y, g y ∂gammaMeasure ν rate := by
  let p := gammaPDFReal ν rate
  have hMeas : Measurable (gammaPDF ν rate) := (measurable_gammaPDFReal ν rate).ennreal_ofReal
  have hI : Integrable (fun y => p y*g y) := by
    have hp : Integrable p := by
      refine integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable ?_ |>.congr ?_
      · rw [lintegral_gammaPDF_eq_one hν hrate]
        exact ENNReal.one_ne_top
      · exact ae_of_all _ fun y => ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hrate y)
    exact hp.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg g.nonneg]
      exact g.le_one)
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul hMeas
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  simp_rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hrate _),smul_eq_mul]
  rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (gammaPDFReal_nonneg hν hrate y) g.nonneg) hI]
  have hBall : 0 < volume (Metric.ball c g.rOut) := by
    rw [Real.volume_ball,ENNReal.ofReal_pos]
    exact mul_pos zero_lt_two g.rOut_pos
  refine hBall.trans_le (measure_mono ?_)
  intro y hy
  have hy₀ : 0 < y := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith only [hy.1,hSupported]
  exact (mul_pos (gammaPDFReal_pos hν hrate hy₀) (g.pos_of_mem_ball hy)).ne'

/-- The factor bump of the concentration argument exists for every positive
shape and rate. Its ordinary gamma mean is zero and its mean after tilting
by the normalized CIR factor is strictly negative. -/
theorem exists_cirConcentratingGammaProfile {ν rate θ : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hθ : 0 < θ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ Function.support b ⊆ Icc (1:ℝ) 4 ∧
      HasCompactSupport b ∧ (∫ y, b y ∂gammaMeasure ν rate) = 0 ∧
      (∫ y, (y/θ)*b y ∂gammaMeasure ν rate) < 0 := by
  let μ := gammaMeasure ν rate
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν hrate
  let g₁ : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let g₂ : ContDiffBump (7/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let m := fun y : ℝ => y/θ
  let P₁ := ∫ y, g₁ y ∂μ
  let P₂ := ∫ y, g₂ y ∂μ
  have hP₁ : 0 < P₁ := integral_gamma_bump_pos hν hrate g₁ (by dsimp only [g₁]; norm_num)
  have hP₂ : 0 < P₂ := integral_gamma_bump_pos hν hrate g₂ (by dsimp only [g₂]; norm_num)
  have hSupp₁ : Function.support g₁ ⊆ Icc (1:ℝ) 2 := by
    intro y hy
    rw [g₁.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    change -(1/4:ℝ) < y-3/2 ∧ y-3/2 < 1/4 at hy
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hSupp₂ : Function.support g₂ ⊆ Icc (3:ℝ) 4 := by
    intro y hy
    rw [g₂.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    change -(1/4:ℝ) < y-7/2 ∧ y-7/2 < 1/4 at hy
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have h₁ : Integrable g₁ μ := g₁.continuous.integrable_of_hasCompactSupport g₁.hasCompactSupport
  have h₂ : Integrable g₂ μ := g₂.continuous.integrable_of_hasCompactSupport g₂.hasCompactSupport
  have hm : Continuous m := continuous_id.div_const θ
  have hm₁ : Integrable (fun y => m y*g₁ y) μ :=
    (hm.mul g₁.continuous).integrable_of_hasCompactSupport g₁.hasCompactSupport.mul_left
  have hm₂ : Integrable (fun y => m y*g₂ y) μ :=
    (hm.mul g₂.continuous).integrable_of_hasCompactSupport g₂.hasCompactSupport.mul_left
  have hL : (∫ y, m y*g₁ y ∂μ) ≤ (2/θ)*P₁ := by
    rw [← integral_const_mul]
    refine integral_mono hm₁ (h₁.const_mul _) (fun y => ?_)
    by_cases hy : y ∈ Function.support g₁
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hSupp₁ hy).2 hθ.le) g₁.nonneg
    · rw [Function.notMem_support.mp hy, mul_zero, mul_zero]
  have hU : (3/θ)*P₂ ≤ ∫ y, m y*g₂ y ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (h₂.const_mul _) hm₂ (fun y => ?_)
    by_cases hy : y ∈ Function.support g₂
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hSupp₂ hy).1 hθ.le) g₂.nonneg
    · rw [Function.notMem_support.mp hy, mul_zero, mul_zero]
  let b := fun y => g₁ y/P₁-g₂ y/P₂
  have hbCS : HasCompactSupport b :=
    (g₁.hasCompactSupport.comp_left (g := fun x => x/P₁) (zero_div _)).sub
      (g₂.hasCompactSupport.comp_left (g := fun x => x/P₂) (zero_div _))
  obtain ⟨hZero,hTilt⟩ := cirConcentratingFactor_mean_and_tilt μ m g₁ g₂
    (div_lt_div_of_pos_right (by norm_num : (2:ℝ) < 3) hθ) h₁ h₂ hm₁ hm₂ hP₁ hP₂ hL hU
  refine ⟨b,(g₁.contDiff.div_const P₁).sub (g₂.contDiff.div_const P₂),?_,hbCS,hZero,hTilt⟩
  intro y hy
  by_contra hn
  have he₁ : y ∉ Function.support g₁ := fun hy => hn ⟨(hSupp₁ hy).1,(hSupp₁ hy).2.trans (by norm_num)⟩
  have he₂ : y ∉ Function.support g₂ := fun hy => hn ⟨(by norm_num : (1:ℝ) ≤ 3).trans (hSupp₂ hy).1,(hSupp₂ hy).2⟩
  exact hy (by simp only [b,Function.notMem_support.mp he₁,Function.notMem_support.mp he₂,zero_div,sub_self])

/-- A nonzero compact price profile with zero Lebesgue integral for the
concentration construction. Its two congruent smooth bumps have disjoint
support inside the unit price interval. -/
theorem exists_cirConcentratingPriceProfile :
    ∃ ϕ : ℝ → ℝ, ContDiff ℝ ∞ ϕ ∧ Function.support ϕ ⊆ Ioo (-1:ℝ) 1 ∧
      HasCompactSupport ϕ ∧ (∫ x, ϕ x) = 0 ∧ ϕ (1/2) = 1 := by
  let g : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let ϕ := fun x : ℝ => g (x-1/2)-g (x+1/2)
  have hC : ContDiff ℝ ∞ g := g.contDiff
  have hC₁ : ContDiff ℝ ∞ (fun x : ℝ => g (x-1/2)) := hC.comp (by fun_prop)
  have hC₂ : ContDiff ℝ ∞ (fun x : ℝ => g (x+1/2)) := hC.comp (by fun_prop)
  have hCS₁ : HasCompactSupport (fun x : ℝ => g (x-1/2)) := g.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (1/2:ℝ))
  have hCS₂ : HasCompactSupport (fun x : ℝ => g (x+1/2)) := g.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (1/2:ℝ))
  refine ⟨ϕ,hC₁.sub hC₂,?_,hCS₁.sub hCS₂,?_,?_⟩
  · intro x hx
    by_contra hn
    have hb (z : ℝ) (hz : z ∉ Ioo (-1/4:ℝ) (1/4)) : g z = 0 := by
      apply g.zero_of_le_dist
      rw [Real.dist_eq,sub_zero]
      change (1/4:ℝ) ≤ |z|
      by_contra h
      obtain ⟨hlo,hhi⟩ := abs_lt.mp (lt_of_not_ge h)
      exact hz ⟨by linarith only [hlo],hhi⟩
    have h₁ : x-1/2 ∉ Ioo (-1/4:ℝ) (1/4) := fun h => hn ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have h₂ : x+1/2 ∉ Ioo (-1/4:ℝ) (1/4) := fun h => hn ⟨by linarith only [h.1],by linarith only [h.2]⟩
    exact hx (by simp only [ϕ,hb _ h₁,hb _ h₂,sub_self])
  · change (∫ x, g (x-1/2)-g (x+1/2)) = 0
    have hShift : (∫ x, g (x-1/2)) = ∫ x, g x := by
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self (⇑g) (-(1/2:ℝ))
    rw [integral_sub (f := fun x => g (x-1/2)) (g := fun x => g (x+1/2))
      (hC₁.continuous.integrable_of_hasCompactSupport hCS₁) (hC₂.continuous.integrable_of_hasCompactSupport hCS₂),
      hShift,integral_add_right_eq_self,sub_self]
  · have hOne : g 0 = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by simp [g]))
    have hZero : g 1 = 0 := g.zero_of_le_dist (by norm_num [g,Real.dist_eq])
    norm_num [ϕ,hOne,hZero]

/-- The factor `1/q` in the amplitude exactly removes the price density
from its mean. No positive lower bound on the density is needed for this
cancellation. -/
theorem cirConcentratingAmplitude_price_mean {q ϕ : ℝ → ℝ} (tC x₀ : ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hq : ∀ x, q x ≠ 0) (hϕ : (∫ x, ϕ x) = 0) :
    (∫ x, q x*(tC*ϕ ((x-x₀)/ℓ)/q x)) = 0 := by
  simp_rw [mul_div_cancel₀ _ (hq _)]
  rw [integral_const_mul,integral_translated_dilated_profile ϕ x₀ hℓ,hϕ,mul_zero,mul_zero]

/-- A common amplitude bound preserves positivity of both the density and
the perturbed tilted mass. -/
theorem cirConcentratingAmplitude_positive {A b B aBound bBound : ℝ}
    (ha : |A| ≤ aBound) (hb : |b| ≤ bBound) (hB : |B| ≤ bBound)
    (hSmall : aBound*bBound ≤ 1/2) : 1/2 ≤ 1+A*b ∧ 1/2 ≤ 1+A*B := by
  have ha₀ := (abs_nonneg _).trans ha
  have h (z : ℝ) (hz : |z| ≤ bBound) : 1/2 ≤ 1+A*z := by
    have he : |A*z| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul ha hz (abs_nonneg _) ha₀).trans hSmall
    linarith only [(abs_le.mp he).1]
  exact ⟨h b hb,h B hB⟩

/-- A smooth unit-scale time cutoff with a flat central plateau. -/
theorem exists_cirConcentratingTimeCutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Function.support χ ⊆ Ioo (-1:ℝ) 1 ∧
      HasCompactSupport χ ∧ (∀ t ∈ Icc (-1/2:ℝ) (1/2), χ t = 1) ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) := by
  let g : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨g,g.contDiff,?_,g.hasCompactSupport,?_,fun _ => ⟨g.nonneg,g.le_one⟩⟩
  · intro t ht
    rw [g.support_eq,Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at ht
    exact ht
  · intro t ht
    apply g.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    change -(1/2:ℝ) ≤ t ∧ t ≤ 1/2
    exact ⟨by linarith only [ht.1],ht.2⟩

/-- Testing the diagonal factor coefficient against the score itself gives
minus its tilted variance times the tilted mean. Thus a nonconstant score
with nonzero tilted mean provides a nonzero factor pairing. -/
theorem cirConcentratingFactor_pairing_eq {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (m b : Y → ℝ) (hm : Integrable m ν)
    (hmb : Integrable (fun y => m y*b y) ν) (hmb₂ : Integrable (fun y => m y*(b y)^2) ν)
    (hM : (∫ y, m y ∂ν) = 1) :
    let B := ∫ y, m y*b y ∂ν
    (∫ y, m y*B*(B-b y)*b y ∂ν) = -B*(∫ y, m y*(b y-B)^2 ∂ν) := by
  intro B
  have hL (y : Y) : m y*B*(B-b y)*b y = B^2*(m y*b y)-B*(m y*(b y)^2) := by ring
  have hR (y : Y) : m y*(b y-B)^2 = m y*(b y)^2-2*B*(m y*b y)+B^2*m y := by ring
  simp_rw [hL,hR]
  rw [integral_sub (f := fun y => B^2*(m y*b y)) (g := fun y => B*(m y*(b y)^2))
      (hmb.const_mul _) (hmb₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (f := fun y => m y*(b y)^2-2*B*(m y*b y)) (g := fun y => B^2*m y)
      (hmb₂.sub (hmb.const_mul _)) (hm.const_mul _),
    integral_sub (f := fun y => m y*(b y)^2) (g := fun y => 2*B*(m y*b y)) hmb₂ (hmb.const_mul _),
    integral_const_mul,integral_const_mul,hM]
  change B^2*B - B*(∫ y, m y*(b y)^2 ∂ν) = -B*((∫ y, m y*(b y)^2 ∂ν)-2*B*B+B^2*1)
  ring

end DufetelleMath.MathematicalFinance
