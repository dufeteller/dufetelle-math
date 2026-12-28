/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.IntegratedTaylorRemainder
import Foundations.MeasureTheory.MeasurableParameterDerivative
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrated Taylor estimates for bounded payoffs under density variations. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.Analysis

/-- A bounded measurable payoff multiplies the integrated density
Taylor budget by its uniform bound. -/
theorem abs_integral_mul_taylor_remainder_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p d e : ℝ → X → ℝ) (hPint : ∀ t, Integrable (p t) μ)
    {payoff : X → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x, |payoff x| ≤ B) :
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun s => p s x) (d t x) t ∧ HasDerivAt (fun s => d s x) (e t x) t) →
    (∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => d t x) 0 1) →
    Integrable (d 0) μ → Measurable (Function.uncurry e) →
    (∀ᵐ t ∂ν, Integrable (e t) μ ∧ (∫ x,|e t x| ∂μ) ≤ M) →
    |(∫ x,payoff x*p 1 x ∂μ)-(∫ x,payoff x*p 0 x ∂μ)-(∫ x,payoff x*d 0 x ∂μ)| ≤ B*M/2 := by
  intro ν hDeriv hAC hD₀ hEM hBound
  let G₀ := fun t x => payoff x*p t x
  let G₁ := fun t x => payoff x*d t x
  let G₂ := fun t x => payoff x*e t x
  have hM (t : ℝ) : Integrable (G₀ t) μ := by
    have hm := hPint t
    apply (hm.norm.const_mul B).mono' (hPay.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖payoff x*p t x‖ ≤ B*‖p t x‖
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hG₁ : Integrable (G₁ 0) μ := by
    apply (hD₀.norm.const_mul B).mono' (hPay.aestronglyMeasurable.mul hD₀.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖payoff x*(d 0 x)‖ ≤ B*‖d 0 x‖
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hMS : Measurable (Function.uncurry G₂) := (hPay.comp measurable_snd).mul hEM
  have hSlice : ∀ᵐ t ∂ν, Integrable (G₂ t) μ ∧ (∫ x,|G₂ t x| ∂μ) ≤ B*M := by
    filter_upwards [hBound] with t ht
    have hDom (x : X) : ‖G₂ t x‖ ≤ B*‖e t x‖ := by
      change ‖payoff x*(e t x)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    have hZ : Integrable (G₂ t) μ := (ht.1.norm.const_mul B).mono'
      (hPay.aestronglyMeasurable.mul ht.1.aestronglyMeasurable) (ae_of_all _ hDom)
    refine ⟨hZ,?_⟩
    have hv := integral_mono hZ.norm (ht.1.norm.const_mul B) hDom
    simp only [Real.norm_eq_abs,integral_const_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left ht.2 hB₀)
  have hG₂ : Integrable (Function.uncurry G₂) (ν.prod μ) := by
    apply (integrable_prod_iff hMS.aestronglyMeasurable).mpr
    refine ⟨hSlice.mono (fun _ h => h.1),?_⟩
    apply (integrable_const (B*M)).mono' hMS.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hSlice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact ht.2
  have hPath : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => G₀ t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => G₁ t x) 0 1 ∧
      (deriv (fun t => G₀ t x) =ᵐ[ν] fun t => G₁ t x) ∧
      (deriv (fun t => G₁ t x) =ᵐ[ν] fun t => G₂ t x) := by
    filter_upwards [hAC] with x hx
    refine ⟨hx.1.const_mul _,hx.2.const_mul _,?_ ,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      exact ((hDeriv t ⟨ht.1.le,ht.2⟩ x).1.const_mul (payoff x)).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      exact ((hDeriv t ⟨ht.1.le,ht.2⟩ x).2.const_mul (payoff x)).deriv
  exact abs_integral_taylor_remainder_le μ G₀ G₁ G₂ (hM 0) (hM 1) hG₁ hG₂ hPath
    (hSlice.mono (fun _ h => h.2))


/-- A probability family expressed by a density has a bounded Borel price
Taylor remainder controlled by the L¹ budget of its second variation. -/
theorem abs_borel_expectation_taylor_remainder_of_density
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (law : ℝ → Measure X) [∀ t, IsProbabilityMeasure (law t)]
    (p d e : ℝ → X → ℝ) (hp : ∀ t, Measurable (p t)) (hp₀ : ∀ t x, 0 ≤ p t x)
    (hLaw : ∀ t, law t = μ.withDensity (fun x => ENNReal.ofReal (p t x)))
    {payoff : X → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x, |payoff x| ≤ B) :
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun s => p s x) (d t x) t ∧ HasDerivAt (fun s => d s x) (e t x) t) →
    (∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => d t x) 0 1) →
    Integrable (d 0) μ → Measurable (Function.uncurry e) →
    (∀ᵐ t ∂ν, Integrable (e t) μ ∧ (∫ x,|e t x| ∂μ) ≤ M) →
    |(∫ x,payoff x ∂law 1)-(∫ x,payoff x ∂law 0)-(∫ x,payoff x*d 0 x ∂μ)| ≤ B*M/2 := by
  intro ν hDeriv hAC hD₀ hEM hBound
  have hId (t : ℝ) (g : X → ℝ) :
      (∫ x,g x ∂law t) = ∫ x,g x*p t x ∂μ := by
    rw [hLaw t,integral_withDensity_eq_integral_toReal_smul ((hp t).ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) g]
    simp only [ENNReal.toReal_ofReal (hp₀ t _),smul_eq_mul,mul_comm]
  have hPint (t : ℝ) : Integrable (p t) μ := by
    have h := hId t (fun _ => 1)
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
    by_contra hN
    rw [integral_undef hN] at h
    exact one_ne_zero h
  rw [hId,hId]
  exact abs_integral_mul_taylor_remainder_le μ p d e hPint hPay hB₀ hB hDeriv hAC hD₀ hEM hBound

/-- Smooth density families admit the bounded Borel Taylor estimate
using relative score budgets integrated under their physical laws. -/
theorem abs_borel_price_taylor_of_physical_density_scores
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (law : ℝ → Measure X) [∀ t, IsProbabilityMeasure (law t)]
    (p : ℝ → X → ℝ) (hm : Measurable (Function.uncurry p))
    (hp : ∀ t x, 0 < p t x) (hC : ∀ x, ContDiff ℝ 2 (fun t => p t x))
    (hLaw : ∀ t, law t = ν.withDensity (fun x => ENNReal.ofReal (p t x)))
    {payoff : X → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let S := fun t x => deriv (fun s => p s x) t/p t x
    let Q := fun t x => deriv (fun s => deriv (fun v => p v x) s) t/p t x
    Integrable (S 0) (law 0) →
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Integrable (Q t) (law t) ∧ (∫ x,|Q t x| ∂law t) ≤ M) →
    |(∫ x,payoff x ∂law 1)-(∫ x,payoff x ∂law 0)-(∫ x,payoff x*S 0 x ∂law 0)| ≤ B*M/2 := by
  intro S Q hS hQ
  let d := fun t x => deriv (fun s => p s x) t
  let e := fun t x => deriv (fun s => d s x) t
  have hd (x : X) : ContDiff ℝ 1 (fun s => d s x) :=
    (show ContDiff ℝ (1+1) (fun s => p s x) from hC x).deriv'
  have hP' (x : X) (t : ℝ) : HasDerivAt (fun s => p s x) (d t x) t :=
    ((hC x).differentiable (by norm_num) t).hasDerivAt
  have hD' (x : X) (t : ℝ) : HasDerivAt (fun s => d s x) (e t x) t :=
    ((hd x).differentiable (by norm_num) t).hasDerivAt
  have hdm : Measurable (Function.uncurry d) :=
    (DufetelleMath.MeasureTheory.measurable_parameter_derivative (fun x t => p t x) (fun x t => d t x)
      (hm.comp measurable_swap) hP').comp measurable_swap
  have hem : Measurable (Function.uncurry e) :=
    (DufetelleMath.MeasureTheory.measurable_parameter_derivative (fun x t => d t x) (fun x t => e t x)
      (hdm.comp measurable_swap) hD').comp measurable_swap
  have hpm (t : ℝ) : Measurable (p t) := hm.comp (measurable_const.prodMk measurable_id)
  have hpReal (t : ℝ) (x : X) : (ENNReal.ofReal (p t x)).toReal = p t x :=
    ENNReal.toReal_ofReal (hp t x).le
  have hmul (t : ℝ) (f : X → ℝ) :
      Integrable f (law t) → Integrable (fun x => p t x*f x) ν := by
    rw [hLaw t,integrable_withDensity_iff_integrable_smul' (hpm t).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    intro h
    simpa only [hpReal,smul_eq_mul] using h
  have hint (t : ℝ) (f : X → ℝ) :
      (∫ x,f x ∂law t) = ∫ x,p t x*f x ∂ν := by
    rw [hLaw t,integral_withDensity_eq_integral_toReal_smul ((hpm t).ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [hpReal,smul_eq_mul]
  have hdEq (x : X) : p 0 x*S 0 x = d 0 x := by
    dsimp only [S,d]
    field_simp [(hp 0 x).ne']
  have heEq (t : ℝ) (x : X) : p t x*Q t x = e t x := by
    dsimp only [Q,e,d]
    field_simp [(hp t x).ne']
  have hdI : Integrable (d 0) ν := by simpa only [hdEq] using hmul 0 (S 0) hS
  have heI : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Integrable (e t) ν ∧ (∫ x,|e t x| ∂ν) ≤ M := by
    filter_upwards [hQ] with t ht
    refine ⟨by simpa only [heEq] using hmul t (Q t) ht.1,?_⟩
    have hNorm (x : X) : p t x*|Q t x| = |e t x| := by
      rw [← abs_of_nonneg (hp t x).le,← abs_mul,heEq]
    rw [hint t (fun x => |Q t x|)] at ht
    simpa only [hNorm] using ht.2
  have hAC : ∀ᵐ x ∂ν, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => d t x) 0 1 :=
    ae_of_all _ (fun x => ⟨((hC x).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn.absolutelyContinuousOnInterval,
      (hd x).contDiffOn.absolutelyContinuousOnInterval⟩)
  have h := abs_borel_expectation_taylor_remainder_of_density ν law p d e hpm
    (fun t x => (hp t x).le) hLaw hPay hB₀ hB (fun t _ x => ⟨hP' x t,hD' x t⟩) hAC hdI hem heI
  have hSource : (∫ x,payoff x*S 0 x ∂law 0) = ∫ x,payoff x*d 0 x ∂ν := by
    rw [hint]
    exact integral_congr_ae (ae_of_all _ (fun x => by
      change p 0 x*(payoff x*S 0 x) = payoff x*d 0 x
      rw [show p 0 x*(payoff x*S 0 x) = payoff x*(p 0 x*S 0 x) by ring,hdEq]))
  rw [hSource]
  exact h

/-- First and second relative scores of a measurable density family
are jointly measurable when the density is C² on each control line. -/
theorem measurable_smooth_density_relative_scores
    {X : Type*} [MeasurableSpace X] (p : ℝ → X → ℝ) (hm : Measurable (Function.uncurry p))
    (hC : ∀ x, ContDiff ℝ 2 (fun t => p t x)) :
    let S := fun t x => deriv (fun s => p s x) t/p t x
    let Q := fun t x => deriv (fun s => deriv (fun v => p v x) s) t/p t x
    Measurable (Function.uncurry S) ∧ Measurable (Function.uncurry Q) := by
  intro S Q
  let d := fun t x => deriv (fun s => p s x) t
  let e := fun t x => deriv (fun s => d s x) t
  have hd (x : X) : ContDiff ℝ 1 (fun s => d s x) :=
    (show ContDiff ℝ (1+1) (fun s => p s x) from hC x).deriv'
  have hP' (x : X) (t : ℝ) : HasDerivAt (fun s => p s x) (d t x) t :=
    ((hC x).differentiable (by norm_num) t).hasDerivAt
  have hD' (x : X) (t : ℝ) : HasDerivAt (fun s => d s x) (e t x) t :=
    ((hd x).differentiable (by norm_num) t).hasDerivAt
  have hdm : Measurable (Function.uncurry d) :=
    (DufetelleMath.MeasureTheory.measurable_parameter_derivative (fun x t => p t x) (fun x t => d t x)
      (hm.comp measurable_swap) hP').comp measurable_swap
  have hem : Measurable (Function.uncurry e) :=
    (DufetelleMath.MeasureTheory.measurable_parameter_derivative (fun x t => d t x) (fun x t => e t x)
      (hdm.comp measurable_swap) hD').comp measurable_swap
  exact ⟨hdm.div hm,hem.div hm⟩

/-- The Borel price Taylor estimate can use the relative score budgets
on a common sampling space for all the physical laws. -/
theorem abs_borel_price_taylor_of_pullback_density_scores
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [SFinite ν]
    (Y : ℝ → Ω → X) (hY : ∀ t, Measurable (Y t))
    (p : ℝ → X → ℝ) (hm : Measurable (Function.uncurry p))
    (hp : ∀ t x, 0 < p t x) (hC : ∀ x, ContDiff ℝ 2 (fun t => p t x))
    (hLaw : ∀ t, μ.map (Y t) = ν.withDensity (fun x => ENNReal.ofReal (p t x)))
    {payoff : X → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let S := fun t x => deriv (fun s => p s x) t/p t x
    let Q := fun t x => deriv (fun s => deriv (fun v => p v x) s) t/p t x
    Integrable (S 0 ∘ Y 0) μ →
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Integrable (Q t ∘ Y t) μ ∧ (∫ w,|Q t (Y t w)| ∂μ) ≤ M) →
    |(∫ w,payoff (Y 1 w) ∂μ)-(∫ w,payoff (Y 0 w) ∂μ)-
      (∫ w,payoff (Y 0 w)*S 0 (Y 0 w) ∂μ)| ≤ B*M/2 := by
  intro S Q hS hQ
  let law := fun t => μ.map (Y t)
  have (t : ℝ) : IsProbabilityMeasure (law t) :=
    (Measure.isProbabilityMeasure_map_iff (hY t).aemeasurable).mpr inferInstance
  have hMeas := measurable_smooth_density_relative_scores p hm hC
  have hmS : Measurable (S 0) := hMeas.1.comp (measurable_const.prodMk measurable_id)
  have hmQ (t : ℝ) : Measurable (Q t) := hMeas.2.comp (measurable_const.prodMk measurable_id)
  have hSI : Integrable (S 0) (law 0) :=
    (integrable_map_measure hmS.aestronglyMeasurable (hY 0).aemeasurable).mpr hS
  have hQI : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Integrable (Q t) (law t) ∧ (∫ x,|Q t x| ∂law t) ≤ M := by
    filter_upwards [hQ] with t ht
    refine ⟨(integrable_map_measure (hmQ t).aestronglyMeasurable (hY t).aemeasurable).mpr ht.1,?_⟩
    have hmAbs : Measurable (fun x => |Q t x|) := by simpa only [Real.norm_eq_abs] using (hmQ t).norm
    change (∫ x,|Q t x| ∂μ.map (Y t)) ≤ M
    rw [integral_map (hY t).aemeasurable hmAbs.aestronglyMeasurable]
    exact ht.2
  have h := abs_borel_price_taylor_of_physical_density_scores ν law p hm hp hC hLaw hPay hB₀ hB hSI hQI
  have hSPay : Measurable (fun x => payoff x*S 0 x) := hPay.mul hmS
  change |(∫ x,payoff x ∂law 1)-(∫ x,payoff x ∂law 0)-(∫ x,payoff x*S 0 x ∂law 0)| ≤ B*M/2 at h
  rw [show law 1 = μ.map (Y 1) from rfl,show law 0 = μ.map (Y 0) from rfl,
    integral_map (hY 1).aemeasurable hPay.aestronglyMeasurable,
    integral_map (hY 0).aemeasurable hPay.aestronglyMeasurable,
    integral_map (hY 0).aemeasurable hSPay.aestronglyMeasurable] at h
  exact h

end DufetelleMath.Analysis
