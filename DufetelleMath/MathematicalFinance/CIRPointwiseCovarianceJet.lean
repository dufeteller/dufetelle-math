/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPointwiseCorrelationBudget
import DufetelleMath.MathematicalFinance.CIRCoefficientJetAlgebra
import Foundations.Analysis.TimeContinuousImageGraphInitialInterval
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Classical price jets of the covariance coefficient for pointwise correlation paths. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀

/-- All derivatives use the same time retraction onto the reference horizon. -/
noncomputable def cirPointwiseCorrelationJet (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ)
    (d : ℕ) (t x : ℝ) : ℝ :=
  iteratedDeriv d (ρ (clampTimeInterval hT₀ t)) x

/-- The normalized covariance has the actual classical derivatives of the correlation. -/
noncomputable def cirPointwiseCovarianceJet (ν rate a₀ ξ : ℝ)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) (d : ℕ) (t x : ℝ) : ℝ :=
  (ξ * Real.sqrt (a₀ * rate / ν)) * cirPointwiseCorrelationJet hT₀ ρ d t x

theorem cirPointwiseCovarianceJet_zero (ν rate a₀ ξ : ℝ)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) (t x : ℝ) :
    cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ 0 t x =
      ρ (clampTimeInterval hT₀ t) x * ξ * Real.sqrt (a₀ * rate / ν) := by
  rw [cirPointwiseCovarianceJet,cirPointwiseCorrelationJet,iteratedDeriv_zero]
  ring

theorem cirPointwiseCovarianceJet_eq_iteratedDeriv (ν rate a₀ ξ : ℝ)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) (d : ℕ) (t x : ℝ) :
    cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ d t x =
      iteratedDeriv d (cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ 0 t) x := by
  simp only [cirPointwiseCovarianceJet,cirPointwiseCorrelationJet]
  exact (iteratedDeriv_const_mul_field (ξ * Real.sqrt (a₀ * rate / ν))
    (ρ (clampTimeInterval hT₀ t))).symm

/-- Pointwise time continuity and the bounded price derivatives give joint
measurability of each lower coefficient, without uniform continuity in time. -/
theorem isCIRBoundedPriceJet_pointwiseCorrelation (τ : Measure ℝ)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x))
    (s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    IsCIRBoundedPriceJet τ (cirPointwiseCorrelationJet hT₀ ρ) (s+2) M := by
  have hc := continuous_pointwise_iteratedPriceDerivative ρ (s+3) hM ht hρ hρB
  refine ⟨hM,?_,ae_of_all _ ?_,ae_of_all _ ?_⟩
  · intro d hd
    have hd' : d < s+3 := Nat.lt_succ_of_le hd
    exact measurable_uncurry_of_continuous_of_measurable
      (u := cirPointwiseCorrelationJet hT₀ ρ d)
      (fun x => (hc d hd' x).comp (clampTimeInterval hT₀).continuous)
      (fun t => (hρ d hd' (clampTimeInterval hT₀ t)).continuous.measurable)
  · intro t d hd x
    exact (Real.norm_eq_abs _).symm.trans_le (hρB d (by omega) (clampTimeInterval hT₀ t) x)
  · intro t d hd x
    unfold cirPointwiseCorrelationJet
    rw [iteratedDeriv_succ]
    exact (hρ d (by omega) (clampTimeInterval hT₀ t) x).hasDerivAt

/-- A common bound for the covariance jet on every initial interval. In fact
the same budget works for every time measure on the clamped field. -/
theorem isCIRBoundedPriceJet_pointwiseCovariance (τ : Measure ℝ) (ν rate a₀ ξ : ℝ)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x))
    (s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    IsCIRBoundedPriceJet τ (cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ)
      (s+1) (|ξ * Real.sqrt (a₀ * rate / ν)| * M) :=
  ((isCIRBoundedPriceJet_pointwiseCorrelation τ hT₀ ρ ht s hM hρ hρB).truncate
    (Nat.le_succ (s+1))).const_mul (ξ * Real.sqrt (a₀ * rate / ν))

/-- The normalization and time restriction agree with those of the stationary
covariance multiplier throughout each initial interval. -/
theorem cirPointwiseCovarianceJet_initialInterval (ν rate a₀ ξ : ℝ) (ha₀ : 0 ≤ a₀)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (hTT₀ : T ≤ T₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) (d : ℕ) (x : ℝ) :
    cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ d t x =
      (Real.sqrt a₀ * ξ * Real.sqrt (rate / ν)) *
        iteratedDeriv d (ρ (initialIntervalTimeInclusion hTT₀ (projIcc 0 T hT t))) x := by
  have ht₀ : t ∈ I := ⟨ht.1,ht.2.trans hTT₀⟩
  have he : ξ * Real.sqrt (a₀ * rate / ν) = Real.sqrt a₀ * ξ * Real.sqrt (rate / ν) := by
    rw [mul_div_assoc,Real.sqrt_mul ha₀]
    ring
  rw [cirPointwiseCovarianceJet,cirPointwiseCorrelationJet,he,clampTimeInterval_apply_of_mem hT₀ ht₀,
    projIcc_of_mem hT ht]
  rfl

/-- The order-zero coefficient on an initial interval is precisely the multiplier
used in the corresponding physical equation. -/
theorem cirPointwiseCovarianceJet_zero_initialInterval_ae (ν rate a₀ ξ : ℝ) (ha₀ : 0 ≤ a₀)
    (hT₀ : 0 ≤ T₀) (ρ : I → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (hTT₀ : T ≤ T₀) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x,
      cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ 0 t x =
        (Real.sqrt a₀ * ξ * Real.sqrt (rate / ν)) *
          ρ (initialIntervalTimeInclusion hTT₀ (projIcc 0 T hT t)) x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x
  rw [cirPointwiseCovarianceJet_initialInterval ν rate a₀ ξ ha₀ hT₀ ρ hT hTT₀
    (Ioc_subset_Icc_self ht),iteratedDeriv_zero]

end DufetelleMath.MathematicalFinance
