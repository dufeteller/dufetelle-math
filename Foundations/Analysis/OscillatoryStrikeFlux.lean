/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A strike-flux perturbation with vanishing size and a nonvanishing density response. -/

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.Analysis

/-- A compactly supported strike flux with amplitude of order two
inverse powers of its frequency. -/
noncomputable def oscillatoryStrikeFlux (ψ : ℝ → ℝ) (N x : ℝ) : ℝ :=
  ψ x * Real.cos (N*x) / N^2

/-- Exact log-strike generator on the oscillating flux. -/
theorem oscillatoryStrikeFlux_generator
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) {N : ℝ} (hN : 0 < N) (x : ℝ) :
    deriv (deriv (oscillatoryStrikeFlux ψ N)) x + deriv (oscillatoryStrikeFlux ψ N) x =
      -ψ x * Real.cos (N*x) -
      (2*deriv ψ x+ψ x)*Real.sin (N*x)/N +
      (deriv (deriv ψ) x+deriv ψ x)*Real.cos (N*x)/N^2 := by
  have hLin (y : ℝ) : HasDerivAt (fun z : ℝ => N*z) N y := by
    simpa using (hasDerivAt_id y).const_mul N
  have hCos (y : ℝ) : HasDerivAt (fun z => Real.cos (N*z)) (-Real.sin (N*y)*N) y :=
    (Real.hasDerivAt_cos (N*y)).comp y (hLin y)
  have hSin (y : ℝ) : HasDerivAt (fun z => Real.sin (N*z)) (Real.cos (N*y)*N) y :=
    (Real.hasDerivAt_sin (N*y)).comp y (hLin y)
  have h₁ (y : ℝ) : HasDerivAt (oscillatoryStrikeFlux ψ N)
      ((deriv ψ y*Real.cos (N*y)-N*ψ y*Real.sin (N*y))/N^2) y := by
    convert ((hψ.differentiable (by simp) y).hasDerivAt.mul (hCos y)).div_const (N^2) using 1
    · rfl
    · ring
  have h₁E : deriv (oscillatoryStrikeFlux ψ N) = fun y =>
      (deriv ψ y*Real.cos (N*y)-N*ψ y*Real.sin (N*y))/N^2 :=
    funext fun y => (h₁ y).deriv
  have hψ₂ : Differentiable ℝ (deriv ψ) :=
    ((contDiff_infty_iff_deriv.mp hψ).2).differentiable (by simp)
  have hA : HasDerivAt (fun y => deriv ψ y*Real.cos (N*y))
      (deriv (deriv ψ) x*Real.cos (N*x)+deriv ψ x*(-Real.sin (N*x)*N)) x :=
    (hψ₂ x).hasDerivAt.mul (hCos x)
  have hB : HasDerivAt (fun y => N*ψ y*Real.sin (N*y))
      (N*deriv ψ x*Real.sin (N*x)+N*ψ x*(Real.cos (N*x)*N)) x :=
    ((hψ.differentiable (by simp) x).hasDerivAt.const_mul N).mul (hSin x)
  have h₂ := ((HasDerivAt.fun_sub hA hB).div_const (N^2)).deriv
  rw [h₁E,h₂]
  field_simp [hN.ne']
  ring

/-- A strike window with a plateau sees an order-one density variation
at the central strike for every positive frequency. -/
theorem oscillatoryStrikeFlux_generator_at_center
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (h₀ : ψ =ᶠ[𝓝 (0:ℝ)] fun _ => 1)
    {N : ℝ} (hN : 0 < N) :
    deriv (deriv (oscillatoryStrikeFlux ψ N)) 0 + deriv (oscillatoryStrikeFlux ψ N) 0 = -1 := by
  have h₁ : deriv ψ =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    simpa only [deriv_const'] using h₀.deriv
  rw [oscillatoryStrikeFlux_generator ψ hψ hN,h₀.eq_of_nhds,h₁.eq_of_nhds,h₁.deriv_eq]
  simp

/-- The flux is uniformly small, whereas the log-strike generator is
uniformly bounded without a small frequency factor. -/
theorem oscillatoryStrikeFlux_bounds
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) {N : ℝ} (hN : 1 ≤ N)
    {A₀ A₁ A₂ : ℝ}
    (h₀ : ∀ x, |ψ x| ≤ A₀) (h₁ : ∀ x, |deriv ψ x| ≤ A₁)
    (h₂ : ∀ x, |deriv (deriv ψ) x| ≤ A₂) (x : ℝ) :
    |oscillatoryStrikeFlux ψ N x| ≤ A₀/N^2 ∧
      |deriv (deriv (oscillatoryStrikeFlux ψ N)) x + deriv (oscillatoryStrikeFlux ψ N) x| ≤
        2*A₀+3*A₁+A₂ := by
  have hPos : 0 < N := (by norm_num : (0:ℝ) < 1).trans_le hN
  have hN2 : (1:ℝ) ≤ N^2 := one_le_pow₀ hN
  have h₀p := (abs_nonneg _).trans (h₀ x)
  have h₁p := (abs_nonneg _).trans (h₁ x)
  have h₂p := (abs_nonneg _).trans (h₂ x)
  have hCos := Real.abs_cos_le_one (N*x)
  have hSin := Real.abs_sin_le_one (N*x)
  constructor
  · rw [oscillatoryStrikeFlux,abs_div,abs_mul,abs_of_nonneg (sq_nonneg N)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg N)
    exact (mul_le_of_le_one_right (abs_nonneg _) hCos).trans (h₀ x)
  · rw [oscillatoryStrikeFlux_generator ψ hψ hPos]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have hTerm₀ : |-ψ x * Real.cos (N*x)| ≤ A₀ := by
      rw [abs_mul,abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) hCos).trans (h₀ x)
    have hTerm₁ : |(2*deriv ψ x+ψ x)*Real.sin (N*x)/N| ≤ 2*A₁ + A₀ := by
      rw [abs_div,abs_of_pos hPos,abs_mul]
      refine (div_le_self (by positivity) hN).trans ?_
      refine (mul_le_of_le_one_right (abs_nonneg _) hSin).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      linarith only [h₀ x,h₁ x]
    have hTerm₂ : |(deriv (deriv ψ) x+deriv ψ x)*Real.cos (N*x)/N^2| ≤ A₂ + A₁ := by
      rw [abs_div,abs_of_nonneg (sq_nonneg N),abs_mul]
      exact (div_le_self (by positivity) hN2).trans
        ((mul_le_of_le_one_right (abs_nonneg _) hCos).trans
          ((abs_add_le _ _).trans (add_le_add (h₂ x) (h₁ x))))
    linarith only [hTerm₀,hTerm₁,hTerm₂]

private theorem oscillatoryStrikeFlux_smooth (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (N : ℝ) : ContDiff ℝ ∞ (oscillatoryStrikeFlux ψ N) :=
  (hψ.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _

private theorem oscillatoryStrikeFlux_support (ψ : ℝ → ℝ) (N : ℝ) :
    tsupport (oscillatoryStrikeFlux ψ N) ⊆ tsupport ψ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_closure
  contrapose! hx
  have hz : ψ x = 0 := notMem_support.mp hx
  exact notMem_support.mpr (by simp [oscillatoryStrikeFlux,hz])

/-- The density perturbation produced by the strike generator preserves
total mass. -/
theorem integral_oscillatoryStrikeFlux_generator_zero
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hS : HasCompactSupport ψ) (N : ℝ) :
    (∫ x, deriv (deriv (oscillatoryStrikeFlux ψ N)) x +
      deriv (oscillatoryStrikeFlux ψ N) x) = 0 := by
  let v := oscillatoryStrikeFlux ψ N
  have h0 := oscillatoryStrikeFlux_smooth ψ hψ N
  have h1 := (contDiff_infty_iff_deriv.mp h0).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have hS0 : HasCompactSupport v := hS.of_isClosed_subset isClosed_closure
    (oscillatoryStrikeFlux_support ψ N)
  have hI0 : Integrable v volume := h0.continuous.integrable_of_hasCompactSupport hS0
  have hI1 : Integrable (deriv v) volume := h1.continuous.integrable_of_hasCompactSupport hS0.deriv
  have hI2 : Integrable (deriv (deriv v)) volume :=
    h2.continuous.integrable_of_hasCompactSupport hS0.deriv.deriv
  rw [integral_add hI2 hI1,
    integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (h1.differentiable (by simp) x).hasDerivAt)
      hI2 hI1,
    integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (h0.differentiable (by simp) x).hasDerivAt)
      hI1 hI0,zero_add]

/-- Positive reference flux and density can absorb perturbations of
fixed strength with vanishing flux size. The projected density
perturbation at the central strike has nonvanishing size. -/
theorem exists_positive_oscillatoryStrikeFlux_perturbations
    (m p : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x) (hp : ∀ x, 0 ≤ p x)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hS : HasCompactSupport ψ)
    (h₀ : ψ =ᶠ[𝓝 (0:ℝ)] fun _ => 1)
    {b : ℝ} (hb : 0 < b) (hLower : ∀ x ∈ tsupport ψ, b ≤ m x ∧ b ≤ p x) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧
      ∀ N ≥ 1, let u := oscillatoryStrikeFlux ψ N
        let d := fun x => deriv (deriv u) x+deriv u x
        (∀ x, 0 ≤ m x+ε*u x ∧ 0 ≤ p x+ε*d x ∧ |ε*u x| ≤ ε*K/N^2) ∧
        (∫ x, d x) = 0 ∧ p 0+ε*d 0 = p 0-ε := by
  have h1 := (contDiff_infty_iff_deriv.mp hψ).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  obtain ⟨A₀,hA₀⟩ := hψ.continuous.bounded_above_of_compact_support hS
  obtain ⟨A₁,hA₁⟩ := h1.continuous.bounded_above_of_compact_support hS.deriv
  obtain ⟨A₂,hA₂⟩ := h2.continuous.bounded_above_of_compact_support hS.deriv.deriv
  have hA₀' (x : ℝ) : |ψ x| ≤ A₀ := hA₀ x
  have hA₁' (x : ℝ) : |deriv ψ x| ≤ A₁ := hA₁ x
  have hA₂' (x : ℝ) : |deriv (deriv ψ) x| ≤ A₂ := hA₂ x
  have hA₀p := (abs_nonneg _).trans (hA₀' 0)
  have hA₁p := (abs_nonneg _).trans (hA₁' 0)
  have hA₂p := (abs_nonneg _).trans (hA₂' 0)
  let C := 2*A₀+3*A₁+A₂
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let ε := b/(1+C)
  have hε : 0 < ε := div_pos hb (by linarith)
  have hεC : ε*C ≤ b := by
    calc
      _ ≤ ε*(1+C) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = b := div_mul_cancel₀ _ (by linarith)
  refine ⟨A₀,ε,hA₀p,hε,?_⟩
  intro N hN u d
  refine ⟨?_,integral_oscillatoryStrikeFlux_generator_zero ψ hψ hS N,?_⟩
  · intro x
    obtain ⟨hu,hd⟩ := oscillatoryStrikeFlux_bounds ψ hψ hN hA₀' hA₁' hA₂' x
    have huC : |u x| ≤ C := by
      refine hu.trans ((div_le_self hA₀p (one_le_pow₀ hN)).trans ?_)
      dsimp only [C]
      linarith only [hA₀p,hA₁p,hA₂p]
    have hAmp : |ε*u x| ≤ ε*A₀/N^2 := by
      rw [abs_mul,abs_of_pos hε,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu hε.le
    have hNonneg : 0 ≤ m x+ε*u x ∧ 0 ≤ p x+ε*d x := by
      by_cases hx : x ∈ tsupport ψ
      · have hmₓ := (hLower x hx).1
        have hpₓ := (hLower x hx).2
        have hboundU := (mul_le_mul_of_nonneg_left huC hε.le).trans hεC
        have hboundD := (mul_le_mul_of_nonneg_left hd hε.le).trans hεC
        exact ⟨by linarith only [hmₓ,neg_abs_le (u x),
            mul_le_mul_of_nonneg_left (neg_abs_le (u x)) hε.le,hboundU],
          by linarith only [hpₓ,mul_le_mul_of_nonneg_left (neg_abs_le (d x)) hε.le,hboundD]⟩
      · have hU : x ∉ tsupport u := fun h => hx (oscillatoryStrikeFlux_support ψ N h)
        have hZ : u x = 0 := by
          by_contra! hn
          exact hU (subset_closure (show x ∈ support u from hn))
        have hD : x ∉ tsupport (deriv u) := fun h => hU (tsupport_deriv_subset h)
        have hdZ : d x = 0 := by
          dsimp only [d]
          rw [deriv_of_notMem_tsupport hD,deriv_of_notMem_tsupport hU,add_zero]
        exact ⟨by simpa only [hZ,mul_zero,add_zero] using hm x,
          by simpa only [hdZ,mul_zero,add_zero] using hp x⟩
    exact ⟨hNonneg.1,hNonneg.2,hAmp⟩
  · have hn : 0 < N := (by norm_num : (0:ℝ) < 1).trans_le hN
    have hd : d 0 = -1 := oscillatoryStrikeFlux_generator_at_center ψ hψ h₀ hn
    rw [hd,mul_neg_one,sub_eq_add_neg]

/-- The separable flux perturbation and its induced density perturbation
satisfy the exact calendar derivative equation for log-strike flux. -/
theorem hasDerivAt_separable_strikeFlux_density
    (χ u : ℝ → ℝ) (hχ : Continuous χ) (τ t x : ℝ) :
    HasDerivAt
      (fun r => (∫ s in τ..r, χ s)*(deriv (deriv u) x + deriv u x)/2)
      ((deriv (deriv (fun y => χ t*u y)) x + deriv (fun y => χ t*u y) x)/2) t := by
  simp only [deriv_const_mul_field', deriv_const_mul_field]
  convert ((hχ.integral_hasStrictDerivAt τ t).hasDerivAt.mul_const
    (deriv (deriv u) x + deriv u x)).div_const 2 using 1
  ring

/-- At the central strike, the calendar integral of the time profile
sets the exact density change, independently of the oscillation frequency. -/
theorem separable_oscillatoryStrikeFlux_density_at_center
    (χ ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (h₀ : ψ =ᶠ[nhds (0:ℝ)] fun _ => 1)
    {N : ℝ} (hN : 0 < N) (τ t : ℝ) :
    let u := oscillatoryStrikeFlux ψ N
    (∫ s in τ..t, χ s)*(deriv (deriv u) 0 + deriv u 0)/2 = -(∫ s in τ..t, χ s)/2 := by
  intro u
  rw [oscillatoryStrikeFlux_generator_at_center ψ hψ h₀ hN,mul_neg_one]

end DufetelleMath.Analysis
