/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DampedVolterraIntegratedSource
import DufetelleMath.MathematicalFinance.DissipativeLampertiSmoothFlow
import DufetelleMath.MathematicalFinance.VarianceClockJacobianMoments
import Foundations.Probability.FiniteMomentsAlgebra

/-! Spatial derivative equations and moment bounds for reserved Gaussian transitions. -/

open Filter MeasureTheory Set
open scoped Interval ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

private theorem abs_damped_response_le_weight_integral
    {A b D V : ℝ → ℝ} (hA : Continuous A) (hb : Continuous b) (hD : Continuous D)
    (hV : Continuous V) (hA₀ : ∀ s, 0 ≤ A s) (hV₀ : ∀ s, 0 ≤ V s)
    {C T : ℝ} (hC : 0 ≤ C) (hDom : ∀ s ∈ Icc 0 T, |b s| ≤ C*V s)
    (hEq : ∀ s ∈ Icc 0 T, D s =
      (∫ r in (0 : ℝ)..s,b r)-(∫ r in (0 : ℝ)..s,A r*D r)) :
    ∀ s ∈ Icc 0 T, |D s| ≤ C*(∫ r in (0 : ℝ)..T,V r) := by
  intro s hs
  calc
    _ ≤ ∫ r in (0 : ℝ)..s,|b r| :=
      Analysis.abs_dampedVolterra_response_le_integral_abs_source hA hb hD hs.1
        (fun r _ => hA₀ r) (fun r hr => hEq r ⟨hr.1,hr.2.trans hs.2⟩)
    _ ≤ ∫ r in (0 : ℝ)..s,C*V r := intervalIntegral.integral_mono_on hs.1
      (hb.abs.intervalIntegrable _ _) ((continuous_const.mul hV).intervalIntegrable _ _)
      (fun r hr => hDom r ⟨hr.1,hr.2.trans hs.2⟩)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hV.intervalIntegrable 0 s) (hV.intervalIntegrable s T)
      have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hs.2 hV₀
      exact mul_le_mul_of_nonneg_left (by linarith only [he,h₀]) hC

/-- The first three derivatives in the Gaussian coordinate have uniform
bounds over the entering state and the reserve. The second and third
responses pay positive powers of the variance clock. -/
theorem abs_varianceClock_reserved_spatial_responses_le
    {u q V a' a'' a''' X G H K : ℝ → ℝ}
    (hu : Continuous u) (hq : Continuous q) (hV : Continuous V)
    (ha' : Continuous a') (ha'' : Continuous a'') (ha''' : Continuous a''') (hX : Continuous X)
    (hG : Continuous G) (hH : Continuous H) (hK : Continuous K)
    (hSign : ∀ z, 0 ≤ a' z) (hV₀ : ∀ s, 0 ≤ V s) (hq₀ : ∀ s, 0 ≤ q s)
    {T U L₂ L₃ : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (huB : ∀ s ∈ Icc 0 T, |u s| ≤ U) (h₂B : ∀ z, |a'' z| ≤ L₂) (h₃B : ∀ z, |a''' z| ≤ L₃) :
    let A := ∫ r in (0 : ℝ)..T,q r
    let V₁ := ∫ r in (0 : ℝ)..T,V r
    let damping := fun r => (u r)^2*V r*a' (X r)
    let B₁ := U*Real.sqrt A
    let B₂ := (U^2*L₂*B₁^2)*V₁
    let B₃ := (U^2*(L₃*B₁^3+3*L₂*B₁*B₂))*V₁
    0 < A →
    (∀ s ∈ Icc 0 T, G s = (∫ r in (0 : ℝ)..s,u r*q r/Real.sqrt A)-
      ∫ r in (0 : ℝ)..s,damping r*G r) →
    (∀ s ∈ Icc 0 T, H s = (∫ r in (0 : ℝ)..s,-((u r)^2*V r*a'' (X r)*(G r)^2))-
      ∫ r in (0 : ℝ)..s,damping r*H r) →
    (∀ s ∈ Icc 0 T, K s = (∫ r in (0 : ℝ)..s,-((u r)^2*V r*(a''' (X r)*(G r)^3+3*a'' (X r)*G r*H r)))-
      ∫ r in (0 : ℝ)..s,damping r*K r) →
    ∀ s ∈ Icc 0 T, |G s| ≤ B₁ ∧ |H s| ≤ B₂ ∧ |K s| ≤ B₃ := by
  intro A V₁ damping B₁ B₂ B₃ hA hEqG hEqH hEqK
  have hD : Continuous damping := ((hu.pow 2).mul hV).mul (ha'.comp hX)
  have hD₀ (s : ℝ) : 0 ≤ damping s := mul_nonneg (mul_nonneg (sq_nonneg _) (hV₀ _)) (hSign _)
  have hAs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hV₁ : 0 ≤ V₁ := intervalIntegral.integral_nonneg_of_forall hT hV₀
  have hB₁ : 0 ≤ B₁ := mul_nonneg hU hAs.le
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  let b := fun r => u r*q r/Real.sqrt A
  have hb : Continuous b := (hu.mul hq).div_const _
  have hB (s : ℝ) (hs : s ∈ Icc 0 T) : |b s| ≤ (U/Real.sqrt A)*q s := by
    dsimp only [b]
    rw [abs_div,abs_mul,abs_of_nonneg (hq₀ s),abs_of_pos hAs,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (huB s hs) hAs.le) (hq₀ s)
  have hGB (s : ℝ) (hs : s ∈ Icc 0 T) : |G s| ≤ B₁ := by
    have h := abs_damped_response_le_weight_integral hD hb hG hq hD₀ hq₀
      (div_nonneg hU hAs.le) hB hEqG s hs
    have he : U/Real.sqrt A*A = B₁ := by
      calc
        _ = U/Real.sqrt A*(Real.sqrt A)^2 :=
          congrArg (fun x => U/Real.sqrt A*x) (Real.sq_sqrt hA.le).symm
        _ = B₁ := by dsimp only [B₁]; field_simp [hAs.ne']
    exact h.trans_eq he
  let b₂ := fun r => -((u r)^2*V r*a'' (X r)*(G r)^2)
  have hb₂ : Continuous b₂ := ((((hu.pow 2).mul hV).mul (ha''.comp hX)).mul (hG.pow 2)).neg
  have hHB : ∀ s ∈ Icc 0 T, |H s| ≤ B₂ := by
    apply abs_damped_response_le_weight_integral hD hb₂ hH hV hD₀ hV₀ (by positivity) ?_ hEqH
    intro r hr
    have hU₂ := pow_le_pow_left₀ (abs_nonneg (u r)) (huB r hr) 2
    have hG₂ := pow_le_pow_left₀ (abs_nonneg (G r)) (hGB r hr) 2
    rw [sq_abs] at hU₂ hG₂
    simp only [b₂,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg (u r)),abs_of_nonneg (sq_nonneg (G r)),abs_of_nonneg (hV₀ r)]
    calc
      _ = ((u r)^2* |a'' (X r)| * (G r)^2)*V r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hU₂ (h₂B _) (abs_nonneg _)
        (sq_nonneg U)) hG₂ (sq_nonneg _) (mul_nonneg (sq_nonneg _) hL₂)) (hV₀ r)
  let b₃ := fun r => -((u r)^2*V r*(a''' (X r)*(G r)^3+3*a'' (X r)*G r*H r))
  have hb₃ : Continuous b₃ := (((hu.pow 2).mul hV).mul (((ha'''.comp hX).mul (hG.pow 3)).add
    (((continuous_const.mul (ha''.comp hX)).mul hG).mul hH))).neg
  have hKB : ∀ s ∈ Icc 0 T, |K s| ≤ B₃ := by
    apply abs_damped_response_le_weight_integral hD hb₃ hK hV hD₀ hV₀ (by positivity) ?_ hEqK
    intro r hr
    have hU₂ := pow_le_pow_left₀ (abs_nonneg (u r)) (huB r hr) 2
    rw [sq_abs] at hU₂
    have h₁ : |a''' (X r)*(G r)^3| ≤ L₃*B₁^3 := by
      simp only [abs_mul,abs_pow]
      exact mul_le_mul (h₃B _) (pow_le_pow_left₀ (abs_nonneg _) (hGB r hr) 3) (by positivity) hL₃
    have h₂ : |3*a'' (X r)*G r*H r| ≤ 3*L₂*B₁*B₂ := by
      simp only [abs_mul,show |(3 : ℝ)| = 3 by norm_num]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (h₂B _) (by norm_num)) (hGB r hr)
          (abs_nonneg _) (by positivity)) (hHB r hr) (abs_nonneg _) (by positivity)
    have h₀ := (abs_add_le (a''' (X r)*(G r)^3) (3*a'' (X r)*G r*H r)).trans (add_le_add h₁ h₂)
    dsimp only [b₃]
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (u r)),abs_of_nonneg (hV₀ r)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hU₂ (hV₀ r)) h₀ (abs_nonneg _) (mul_nonneg (sq_nonneg U) (hV₀ r))).trans_eq (by ring)
  exact fun s hs => ⟨hGB s hs,hHB s hs,hKB s hs⟩

/-- Bounds for the actual Gaussian-coordinate derivatives of the
variance-clock flow, uniform in the Gaussian coordinate and starting value. -/
theorem varianceClock_reserved_spatial_jet_budget
    {T : ℝ} (hT : 0 ≤ T) (u q V input : C(Icc (0 : ℝ) T,ℝ)) (X : ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a a' a'' a''' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a')
    (ha'' : Continuous a'') (ha''' : Continuous a''')
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hDa' : ∀ z, HasDerivAt a' (a'' z) z)
    (hDa'' : ∀ z, HasDerivAt a'' (a''' z) z) (hX : ContDiff ℝ 3 X)
    (hSign : ∀ z, 0 ≤ a' z) (hV : ∀ s, 0 ≤ V s) (hq : ∀ s, 0 ≤ q s)
    {U L₂ L₃ : ℝ} (hU : 0 ≤ U) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (huB : ∀ s, |u s| ≤ U) (h₂B : ∀ z, |a'' z| ≤ L₂) (h₃B : ∀ z, |a''' z| ≤ L₃) :
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let V₁ := ∫ r in (0 : ℝ)..T,V (cl r)
    let B₁ := U*Real.sqrt A
    let B₂ := (U^2*L₂*B₁^2)*V₁
    let B₃ := (U^2*(L₃*B₁^3+3*L₂*B₁*B₂))*V₁
    0 < A →
    (∀ g t, X g t = input t+g*((∫ r in (0 : ℝ)..t.val,u (cl r)*q (cl r))/Real.sqrt A)-
      ∫ r in (0 : ℝ)..t.val,(u (cl r))^2*V (cl r)*a (X g (cl r))) →
    ∀ g (t : Icc (0 : ℝ) T), |deriv X g t| ≤ B₁ ∧
      |deriv (deriv X) g t| ≤ B₂ ∧ |deriv (deriv (deriv X)) g t| ≤ B₃ := by
  intro cl A V₁ B₁ B₂ B₃ hA hEq
  let P := C(Icc (0 : ℝ) T,ℝ)
  let drive : P := (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap hT (u*q)
  let w : P := u^2*V
  have hD (t : Icc (0 : ℝ) T) :
      drive t = (∫ r in (0 : ℝ)..t.val,u (cl r)*q (cl r))/Real.sqrt A := by
    change (Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..t.val,u (cl r)*q (cl r)) = _
    rw [div_eq_mul_inv,mul_comm]
  have hE (g : ℝ) (t : Icc (0 : ℝ) T) :
      X g t = input t+g*drive t-∫ r in (0 : ℝ)..t.val,w (cl r)*a (X g (cl r)) := by
    rw [hD]
    exact hEq g t
  have hJets := lamperti_reserved_spatial_variation_eqs hT input drive w X ha ha' ha'' ha'''
    hDa hDa' hDa'' hX hE
  intro g t
  let extend := fun (p : P) s => p (cl s)
  let G := extend (deriv X g)
  let H := extend (deriv (deriv X) g)
  let K := extend (deriv (deriv (deriv X)) g)
  have hc (f : P) : Continuous (extend f) := f.continuous.comp continuous_projIcc
  let A₀ := fun s => (u (cl s))^2*V (cl s)*a' (X g (cl s))
  let b₂ := fun s => (u (cl s))^2*V (cl s)*a'' (X g (cl s))*(G s)^2
  let b₃ := fun s => (u (cl s))^2*V (cl s)*(a''' (X g (cl s))*(G s)^3+3*a'' (X g (cl s))*G s*H s)
  have ha₀ : Continuous A₀ := (((hc u).pow 2).mul (hc V)).mul (ha'.comp (hc (X g)))
  have hb₂ : Continuous b₂ := ((((hc u).pow 2).mul (hc V)).mul (ha''.comp (hc (X g)))).mul ((hc _).pow 2)
  have hb₃ : Continuous b₃ := (((hc u).pow 2).mul (hc V)).mul
    (((ha'''.comp (hc (X g))).mul ((hc _).pow 3)).add
      (((continuous_const.mul (ha''.comp (hc (X g)))).mul (hc _)).mul (hc _)))
  have hsVal (s : ℝ) (hs : s ∈ Icc 0 T) : (cl s).val = s := congrArg Subtype.val (projIcc_of_mem hT hs)
  have eq₁ (s : ℝ) (hs : s ∈ Icc 0 T) :
      G s = (∫ r in (0 : ℝ)..s,u (cl r)*q (cl r)/Real.sqrt A)-
        ∫ r in (0 : ℝ)..s,A₀ r*G r := by
    have he := (hJets g (cl s)).1
    rw [hD,hsVal s hs] at he
    rw [intervalIntegral.integral_div]
    exact he
  have eq₂ (s : ℝ) (hs : s ∈ Icc 0 T) :
      H s = (∫ r in (0 : ℝ)..s,-b₂ r)-(∫ r in (0 : ℝ)..s,A₀ r*H r) := by
    rw [intervalIntegral.integral_neg]
    have he := (hJets g (cl s)).2.1
    rw [hsVal s hs] at he
    change H s = -(∫ r in (0 : ℝ)..s,(A₀*H) r+b₂ r) at he
    rw [intervalIntegral.integral_add ((ha₀.mul (hc _)).intervalIntegrable _ _) (hb₂.intervalIntegrable _ _)] at he
    simp only [Pi.mul_apply] at he
    linarith only [he]
  have eq₃ (s : ℝ) (hs : s ∈ Icc 0 T) :
      K s = (∫ r in (0 : ℝ)..s,-b₃ r)-(∫ r in (0 : ℝ)..s,A₀ r*K r) := by
    rw [intervalIntegral.integral_neg]
    have he := (hJets g (cl s)).2.2
    rw [hsVal s hs] at he
    change K s = -(∫ r in (0 : ℝ)..s,(A₀*K) r+b₃ r) at he
    rw [intervalIntegral.integral_add ((ha₀.mul (hc _)).intervalIntegrable _ _) (hb₃.intervalIntegrable _ _)] at he
    simp only [Pi.mul_apply] at he
    linarith only [he]
  have h := abs_varianceClock_reserved_spatial_responses_le (hc u) (hc q) (hc V)
    ha' ha'' ha''' (hc (X g)) (hc (deriv X g)) (hc (deriv (deriv X) g)) (hc (deriv (deriv (deriv X)) g))
    hSign (fun r => hV (cl r)) (fun r => hq (cl r)) hT hU hL₂ hL₃ (fun r _ => huB (cl r)) h₂B h₃B
    hA eq₁ eq₂ eq₃ t.val t.2
  simpa only [extend,cl,projIcc_val] using h

/-- Positive moments of the reserved clock and total occupation control
all finite moments of the first three spatial jets, uniformly in the
frozen entering state. -/
theorem varianceClock_reserved_spatial_jet_all_finite_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A W J J₁ J₂ : Ω → ℝ)
    (hA : HasAllFiniteMoments μ (fun z => Real.sqrt (A z))) (hW : HasAllFiniteMoments μ W)
    (hmJ : AEStronglyMeasurable J μ) (hmJ₁ : AEStronglyMeasurable J₁ μ) (hmJ₂ : AEStronglyMeasurable J₂ μ)
    (U L₂ L₃ : ℝ) :
    let B₁ := fun z => U*Real.sqrt (A z)
    let B₂ := fun z => (U^2*L₂*(B₁ z)^2)*W z
    let B₃ := fun z => (U^2*(L₃*(B₁ z)^3+3*L₂*B₁ z*B₂ z))*W z
    (∀ᵐ z ∂μ, |J z| ≤ B₁ z ∧ |J₁ z| ≤ B₂ z ∧ |J₂ z| ≤ B₃ z) →
    HasAllFiniteMoments μ J ∧ HasAllFiniteMoments μ J₁ ∧ HasAllFiniteMoments μ J₂ := by
  intro B₁ B₂ B₃ hB
  have h₁ : HasAllFiniteMoments μ B₁ := (HasAllFiniteMoments.const U).mul hA
  have h₂ : HasAllFiniteMoments μ B₂ :=
    ((HasAllFiniteMoments.const (U^2*L₂)).mul (h₁.pow 2)).mul hW
  have h₃ : HasAllFiniteMoments μ B₃ :=
    ((HasAllFiniteMoments.const (U^2)).mul
      (((HasAllFiniteMoments.const L₃).mul (h₁.pow 3)).add
        (((HasAllFiniteMoments.const (3*L₂)).mul h₁).mul h₂))).mul hW
  refine ⟨fun p hp => (h₁ p hp).mono' hmJ ?_,fun p hp => (h₂ p hp).mono' hmJ₁ ?_,
    fun p hp => (h₃ p hp).mono' hmJ₂ ?_⟩
  · simpa only [Real.norm_eq_abs] using hB.mono (fun _ h => h.1)
  · simpa only [Real.norm_eq_abs] using hB.mono (fun _ h => h.2.1)
  · simpa only [Real.norm_eq_abs] using hB.mono (fun _ h => h.2.2)

/-- A polynomial Jacobian lower bound gives reciprocal moments at every
finite exponent once both clock powers have the needed integrability. -/
theorem varianceClock_reserved_inverseJacobian_all_finite_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A J : Ω → ℝ} (hAm : Measurable A) (hJm : Measurable J) (hA : ∀ᵐ z ∂μ, 0 < A z)
    {lo C : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C)
    (hJac : ∀ᵐ z ∂μ, lo*Real.sqrt (A z)/(1+C*A z) ≤ J z)
    (hMom : ∀ p : ℝ, Integrable (fun z => (A z)^p) μ) :
    HasAllFiniteMoments μ (fun z => (J z)⁻¹) := by
  intro p hp
  by_cases h0 : p = 0
  · rw [h0]
    exact memLp_zero_iff_aestronglyMeasurable.mpr hJm.inv.aestronglyMeasurable
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos h0 hp
    rw [← ENNReal.ofReal_toReal hp]
    exact varianceClock_terminal_jacobian_inv_memLp μ hAm hJm hA hlo hC hp' hJac
      (hMom _) (hMom _)

/-- Pure reserve partials of a jointly smooth reference path have the
spatial variance-clock budgets along the base slice. -/
theorem varianceClock_reference_reserve_partial_budgets
    {T : ℝ} (hT : 0 ≤ T) (u q V input : C(Icc (0 : ℝ) T,ℝ)) (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X)
    (hSign : ∀ x, 0 ≤ deriv a x) (hV : ∀ s, 0 ≤ V s) (hq : ∀ s, 0 ≤ q s)
    {U K M : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hu : ∀ s, |u s| ≤ U) (hK' : ∀ x, |deriv (deriv a) x| ≤ K)
    (hM' : ∀ x, |deriv (deriv (deriv a)) x| ≤ M) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let V₁ := ∫ r in (0 : ℝ)..T,V (cl r)
    let G₀ := U*Real.sqrt A
    let H₀ := (U^2*K*G₀^2)*V₁
    let K₀ := (U^2*(M*G₀^3+3*K*G₀*H₀))*V₁
    0 < A →
    (∀ g t, X (0,g) t = input t+g*((∫ r in (0 : ℝ)..t.val,u (cl r)*q (cl r))/Real.sqrt A)-
      ∫ r in (0 : ℝ)..t.val,(u (cl r))^2*V (cl r)*a (X (0,g) (cl r))) →
    let Dg := fun H : ℝ × ℝ → C(I,ℝ) => fun z => fderiv ℝ H z ((0 : ℝ),1)
    ∀ g (t : I), |Dg X (0,g) t| ≤ G₀ ∧ |Dg (Dg X) (0,g) t| ≤ H₀ ∧
      |Dg (Dg (Dg X)) (0,g) t| ≤ K₀ := by
  intro I cl A V₁ B₁ B₂ B₃ hA hEq Dg g t
  let E := C(I,ℝ)
  let X₀ := fun g => X (0,g)
  have hX₀ : ContDiff ℝ 3 X₀ := hX.comp (contDiff_const.prodMk contDiff_id)
  have ha₁ : ContDiff ℝ 2 (deriv a) := (show ContDiff ℝ (2+1) a from ha).deriv'
  have ha₂ : ContDiff ℝ 1 (deriv (deriv a)) := (show ContDiff ℝ (1+1) (deriv a) from ha₁).deriv'
  have hd (H : ℝ × ℝ → E) (h : Differentiable ℝ H) :
      deriv (fun z => H (0,z)) = fun z => Dg H (0,z) := by
    funext z
    have hl : HasDerivAt (fun s : ℝ => ((0 : ℝ),s)) ((0 : ℝ),1) z :=
      (hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)
    exact ((h (0,z)).hasFDerivAt.comp_hasDerivAt z hl).deriv
  have hC₁ : ContDiff ℝ 2 (Dg X) := (hX.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hC₂ : ContDiff ℝ 1 (Dg (Dg X)) := (hC₁.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hh := varianceClock_reserved_spatial_jet_budget hT u q V input X₀ ha.continuous ha₁.continuous
    ha₂.continuous (ha₂.continuous_deriv le_rfl)
    (fun x => ((ha.differentiable (by norm_num)) x).hasDerivAt)
    (fun x => ((ha₁.differentiable (by norm_num)) x).hasDerivAt)
    (fun x => ((ha₂.differentiable (by norm_num)) x).hasDerivAt)
    hX₀ hSign hV hq hU hK hM hu hK' hM' hA hEq g t
  change |deriv X₀ g t| ≤ B₁ ∧ |deriv (deriv X₀) g t| ≤ B₂ ∧
    |deriv (deriv (deriv X₀)) g t| ≤ B₃ at hh
  rw [show deriv X₀ = _ from hd X (hX.differentiable (by norm_num)),
    hd (Dg X) (hC₁.differentiable (by norm_num)),hd (Dg (Dg X)) (hC₂.differentiable (by norm_num))] at hh
  exact hh

end DufetelleMath.MathematicalFinance
