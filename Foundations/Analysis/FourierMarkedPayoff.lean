/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ComplexPriceCauchy
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Fourier superposition of prices on a finite set of observation dates. -/

open Complex Filter MeasureTheory Metric Set Finset
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap

set_option autoImplicit false

namespace DufetelleMath.Analysis

set_option maxHeartbeats 1400000 in
/-- A Schwartz density in frequency offsets the product of polynomial
operator bounds for marks at finitely many observations. -/
theorem integrable_schwartz_mul_marked_frequency_weights
    {n : ℕ} (j : ℕ) (φ : 𝓢((EuclideanSpace ℝ (Fin n)),ℂ)) :
    Integrable (fun ξ => ‖φ ξ‖ * ∏ i : Fin n, (1+|ξ i|)^j) volume := by
  let k := n*j
  have h₁ := φ.integrable_pow_mul volume k
  have h₂ := φ.integrable (μ := volume) |>.norm
  let B := fun ξ : EuclideanSpace ℝ (Fin n) => (2:ℝ)^k * (‖φ ξ‖ + ‖ξ‖^k*‖φ ξ‖)
  have hB : Integrable B volume := (h₂.add h₁).const_mul _
  have hMeas : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) => ‖φ ξ‖ * ∏ i : Fin n, (1+|ξ i|)^j) :=
    φ.continuous.norm.mul (continuous_finsetProd _ (fun i _ =>
      (continuous_const.add ((PiLp.continuous_apply _ _ i).abs)).pow j))
  apply hB.mono' hMeas.aestronglyMeasurable
  exact ae_of_all _ fun ξ => by
    have hProd : (∏ i : Fin n, (1+|ξ i|)^j) ≤ (1+‖ξ‖)^k := by
      calc
        _ ≤ ∏ _i : Fin n, (1+‖ξ‖)^j := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro i _
          apply pow_le_pow_left₀ (by positivity)
          exact add_le_add le_rfl (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i)
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,show j*n = k from mul_comm j n]
    have hPow : (1+‖ξ‖)^k ≤ (2:ℝ)^k*(1+‖ξ‖^k) := by
      by_cases h : ‖ξ‖ ≤ 1
      · have h' : (1+‖ξ‖)^k ≤ (2:ℝ)^k :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        exact h'.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      · have h' : (1+‖ξ‖)^k ≤ (2*‖ξ‖)^k :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge h]) _
        rw [mul_pow] at h'
        exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hProd.trans hPow) (norm_nonneg _)).trans_eq (by dsimp only [B]; ring)

/-- In particular, the Fourier transform of a smooth compactly
supported payoff can be integrated against all polynomial bounds of
the individual marked propagator factors. -/
theorem integrable_fourier_compact_payoff_marked_frequency_weights
    {n : ℕ} (j : ℕ) {f : (EuclideanSpace ℝ (Fin n)) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hS : HasCompactSupport f) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => ‖(𝓕 f) ξ‖ * ∏ i : Fin n, (1+|ξ i|)^j) volume := by
  let g := hS.toSchwartzMap hf
  let Fg : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕 g
  have he : (Fg : EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕 f := SchwartzMap.fourier_coe g
  rw [← he]
  exact integrable_schwartz_mul_marked_frequency_weights j Fg

/-- The inverse Fourier character at the observations, written as one
factor for each fixing. -/
noncomputable def markedFourierCharacter {n : ℕ}
    (ξ x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∏ i : Fin n, Complex.exp (↑(2 * Real.pi * (ξ i * x i)) * Complex.I)

theorem markedFourierCharacter_eq_exp_inner {n : ℕ}
    (ξ x : EuclideanSpace ℝ (Fin n)) :
    markedFourierCharacter ξ x = Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I) := by
  have h : ⟪ξ,x⟫ = ∑ i : Fin n, ξ i * x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  rw [markedFourierCharacter, h, Finset.mul_sum, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]

theorem norm_markedFourierCharacter {n : ℕ} (ξ x : EuclideanSpace ℝ (Fin n)) :
    ‖markedFourierCharacter ξ x‖ = 1 := by
  rw [markedFourierCharacter_eq_exp_inner, Complex.norm_exp]
  simp

/-- Fourier inversion and Fubini identify the superposition of marked
prices with the actual payoff integral under any joint fixing law. -/
theorem integral_schwartz_payoff_eq_integral_markedFourierCharacter
    {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν]
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, φ x ∂ν) =
      ∫ ξ, (𝓕 φ) ξ * (∫ x, markedFourierCharacter ξ x ∂ν) := by
  let G := fun (ξ x : EuclideanSpace ℝ (Fin n)) => (𝓕 φ) ξ * markedFourierCharacter ξ x
  have hG : Continuous (Function.uncurry G) := by
    simp only [G, markedFourierCharacter_eq_exp_inner]
    fun_prop
  have hN (ξ x : EuclideanSpace ℝ (Fin n)) : ‖G ξ x‖ = ‖(𝓕 φ) ξ‖ := by
    simp [G, norm_markedFourierCharacter]
  have hI : Integrable (Function.uncurry G) (volume.prod ν) := by
    rw [integrable_prod_iff hG.aestronglyMeasurable]
    change (∀ᵐ ξ ∂volume, Integrable (G ξ) ν) ∧
      Integrable (fun ξ => ∫ x, ‖G ξ x‖ ∂ν) volume
    constructor
    · refine ae_of_all _ fun ξ => (integrable_const ‖(𝓕 φ) ξ‖).mono' ?_ ?_
      · exact (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact ae_of_all _ fun x => (hN ξ x).le
    · simp_rw [hN, integral_const, smul_eq_mul]
      exact (SchwartzMap.integrable (𝓕 φ) (μ := volume)).norm.const_mul _
  have hInv (x : EuclideanSpace ℝ (Fin n)) : φ x = ∫ ξ, G ξ x := by
    let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕 φ
    have h : 𝓕⁻ ψ = φ := FourierTransform.fourierInv_fourier_eq φ
    rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    change (∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • ψ ξ) = _
    simp_rw [ψ, G, markedFourierCharacter_eq_exp_inner, smul_eq_mul, mul_comm]
  calc
    (∫ x, φ x ∂ν) = (∫ x, (∫ ξ, G ξ x) ∂ν) := integral_congr_ae (ae_of_all _ hInv)
    _ = ∫ ξ, ∫ x, G ξ x ∂ν := (integral_integral_swap hI).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun ξ => integral_const_mul _ _)

/-- Analytic marked sections on a common disc with polynomial growth in
the frequencies give an analytic smooth-payoff price. The first
derivative and the Cauchy budget use the same Fourier representation. -/
theorem analytic_fourier_marked_price_of_polynomial_bound
    {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (j : ℕ)
    (v : EuclideanSpace ℝ (Fin n) → ℂ → ℂ)
    {r : ℝ≥0} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      DiffContOnCl ℂ (v ξ) (ball 0 r) ∧
        ∀ z ∈ sphere 0 r, ‖v ξ z‖ ≤ C * ∏ i : Fin n, (1+|ξ i|)^j)
    (hMeas : ∀ k : ℕ, AEStronglyMeasurable (fun ξ => iteratedDeriv k (v ξ) 0) volume)
    (hEval : ∀ z ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun ξ => v ξ z) volume) :
    let V := fun z => ∫ ξ, (𝓕 φ) ξ * v ξ z
    let D := ∫ ξ, (𝓕 φ) ξ * deriv (v ξ) 0
    let P := C * ∫ ξ, ‖(𝓕 φ) ξ‖ * ∏ i : Fin n, (1+|ξ i|)^j
    AnalyticOnNhd ℂ V (ball 0 r) ∧ HasDerivAt V D 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ (r : ℝ)/2 → ‖V z-V 0-D*z‖ ≤ 2*P*‖z‖^2/(r : ℝ)^2 := by
  intro V D P
  let F : EuclideanSpace ℝ (Fin n) → ℂ := (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  let p := fun ξ : EuclideanSpace ℝ (Fin n) => C * (‖F ξ‖ * ∏ i : Fin n, (1+|ξ i|)^j)
  let f := fun ξ z => F ξ * v ξ z
  have hp : Integrable p volume :=
    (integrable_schwartz_mul_marked_frequency_weights j (𝓕 φ)).const_mul C
  have hp₀ : ∀ᵐ ξ ∂volume, 0 ≤ p ξ := ae_of_all _ fun ξ => by dsimp only [p]; positivity
  have hf : ∀ᵐ ξ ∂volume, DiffContOnCl ℂ (f ξ) (ball 0 r) ∧
      ∀ z ∈ sphere 0 r, ‖f ξ z‖ ≤ p ξ := by
    filter_upwards [hv] with ξ hξ
    refine ⟨?_,fun z hz => ?_⟩
    · exact ⟨hξ.1.differentiableOn.const_mul _,
        continuousOn_const.mul hξ.1.continuousOn⟩
    · rw [show ‖f ξ z‖ = ‖F ξ‖ * ‖v ξ z‖ by simp [f]]
      exact (mul_le_mul_of_nonneg_left (hξ.2 z hz) (norm_nonneg _)).trans_eq
        (by dsimp only [p]; ring)
  have hm (k : ℕ) : AEStronglyMeasurable (fun ξ => iteratedDeriv k (f ξ) 0) volume := by
    simp_rw [f, iteratedDeriv_const_mul_field]
    exact (SchwartzMap.continuous (𝓕 φ)).aestronglyMeasurable.mul (hMeas k)
  have hFI (z : ℂ) (hz : ‖z‖ ≤ (r : ℝ)/2) : Integrable (fun ξ => f ξ z) volume := by
    have hz' : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]
      exact hz.trans_lt (half_lt_self (show 0 < (r : ℝ) from hr))
    apply hp.mono' ((SchwartzMap.continuous (𝓕 φ)).aestronglyMeasurable.mul (hEval z hz'))
    filter_upwards [hf] with ξ hξ
    exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball hξ.1
      (fun w hw => hξ.2 w (frontier_ball_subset_sphere hw)) (subset_closure hz')
  have hdI : Integrable (fun ξ => deriv (f ξ) 0) volume := by
    apply (hp.div_const r).mono' (by simpa only [iteratedDeriv_one] using hm 1)
    filter_upwards [hf] with ξ hξ
    simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, iteratedDeriv_one] using
      norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 (show 0 < (r : ℝ) from hr) hξ.1 hξ.2
  have hA := hasFPowerSeriesOnBall_integral_of_cauchy_envelope volume f hr p hp hf hm
  obtain ⟨hD,hB⟩ := integral_cauchy_linear_remainder_and_deriv volume f hr p hp hp₀ hf hFI hdI
  have hP : (∫ ξ, p ξ) = P := integral_const_mul _ _
  have hDeriv : (∫ ξ, deriv (f ξ) 0) = D := by
    simp_rw [f, deriv_const_mul_field]
    rfl
  rw [hDeriv] at hD hB
  rw [hP] at hB
  refine ⟨fun z hz => hA.analyticAt_of_mem ?_,hD,hB⟩
  rw [mem_eball_zero_iff, enorm_lt_coe]
  exact NNReal.coe_lt_coe.mp (by simpa only [mem_ball, dist_zero_right, coe_nnnorm] using hz)

/-- A compactly supported smooth payoff on the joint fixing law has an
analytic extension along a market line whenever the marked prices have
extensions with a common disc and polynomial frequency bounds. -/
theorem analytic_extension_compact_payoff_of_marked_prices
    {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hSupp : HasCompactSupport φ) (j : ℕ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (hν : ∀ t, IsFiniteMeasure (ν t))
    (v : EuclideanSpace ℝ (Fin n) → ℂ → ℂ)
    {r : ℝ≥0} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      DiffContOnCl ℂ (v ξ) (ball 0 r) ∧
        ∀ z ∈ sphere 0 r, ‖v ξ z‖ ≤ C * ∏ i : Fin n, (1+|ξ i|)^j)
    (hMeas : ∀ k : ℕ, AEStronglyMeasurable (fun ξ => iteratedDeriv k (v ξ) 0) volume)
    (hEval : ∀ z ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun ξ => v ξ z) volume)
    (hMatch : ∀ t : ℝ, |t| < r → ∀ᵐ ξ ∂volume,
      v ξ t = ∫ x, markedFourierCharacter ξ x ∂ν t) :
    let D := ∫ ξ, (𝓕 φ) ξ * deriv (v ξ) 0
    let P := C * ∫ ξ, ‖(𝓕 φ) ξ‖ * ∏ i : Fin n, (1+|ξ i|)^j
    ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V (ball 0 r) ∧ HasDerivAt V D 0 ∧
      (∀ t : ℝ, |t| < r → V t = ∫ x, φ x ∂ν t) ∧
      (∀ z : ℂ, ‖z‖ ≤ (r : ℝ)/2 → ‖V z-V 0-D*z‖ ≤ 2*P*‖z‖^2/(r : ℝ)^2) := by
  intro D P
  let g := hSupp.toSchwartzMap hφ
  have hFourier : ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕 φ :=
    SchwartzMap.fourier_coe g
  obtain ⟨hA,hD,hR⟩ := analytic_fourier_marked_price_of_polynomial_bound g j v hr hC hv hMeas hEval
  let V := fun z => ∫ ξ, (𝓕 φ) ξ * v ξ z
  rw [hFourier] at hA hD hR
  refine ⟨V,hA,hD,fun t ht => ?_,hR⟩
  let _ := hν t
  calc
    V t = ∫ ξ, (𝓕 g) ξ * (∫ x, markedFourierCharacter ξ x ∂ν t) := by
      apply integral_congr_ae
      filter_upwards [hMatch t ht] with ξ hξ
      rw [hξ, congrFun hFourier ξ]
    _ = ∫ x, φ x ∂ν t :=
      (integral_schwartz_payoff_eq_integral_markedFourierCharacter (ν t) g).symm

end DufetelleMath.Analysis
