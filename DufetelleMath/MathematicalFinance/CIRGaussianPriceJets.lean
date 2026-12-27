/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPolynomialJetBudgets
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCoefficientIdentities
import DufetelleMath.MathematicalFinance.CIRSourceCoefficients

/-! Classical coefficient jets for the compensated Gaussian source terms. -/

open MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {a b ν rate ξ T₀ : ℝ}

/-- The logarithmic price score and its derivatives, extended by projection in time. -/
noncomputable def cirGaussianLogScoreJet (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (k : ℕ) (t x : ℝ) : ℝ :=
  cirCompensatedGaussian_polynomialPath ha hb
    ((cirRelativePriceJetDerivation : MvPolynomial ℕ ℝ → MvPolynomial ℕ ℝ)^[k] (MvPolynomial.X 1))
    (projIcc 0 T₀ hT₀ t) x

/-- At the compensated reference the covariance coefficient is the drift divided by ν. -/
noncomputable def cirGaussianCovarianceJet (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (ν : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  cirPriceSourceValueJet (a/2/ν) (cirGaussianLogScoreJet ha hb hT₀)

private theorem cirGaussianLogScoreJet_ratio (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (t x : ℝ) : cirGaussianLogScoreJet ha hb hT₀ 0 t x =
      cirGaussianCompensatedPriceDensity_jetRatio b 1 (a * projIcc 0 T₀ hT₀ t) x := by
  unfold cirGaussianLogScoreJet
  rw [Function.iterate_zero_apply,cirCompensatedGaussian_polynomialPath_apply,MvPolynomial.eval_X]

theorem cirGaussianLogScoreJet_zero (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (t x : ℝ) : cirGaussianLogScoreJet ha hb hT₀ 0 t x =
      deriv (cirGaussianCompensatedPriceDensityAt a b (projIcc 0 T₀ hT₀ t)) x /
        cirGaussianCompensatedPriceDensityAt a b (projIcc 0 T₀ hT₀ t) x := by
  rw [cirGaussianLogScoreJet_ratio,cirGaussianCompensatedPriceDensity_jetRatio,iteratedDeriv_one]
  rfl

theorem cirGaussianCovarianceJet_zero (ha : 0 < a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (hν : 0 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (t x : ℝ) :
    cirGaussianCovarianceJet ha.le hb hT₀ ν 0 t x =
      cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
        (cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate)) (projIcc 0 T₀ hT₀ t) x := by
  rw [cirGaussianCompensatedCovariancePath_eq ha hb hν hr hξ,
    cirGaussianCompensatedDriftPath_apply,cirGaussianCovarianceJet,cirPriceSourceValueJet_zero,
    cirGaussianLogScoreJet_ratio,div_mul_eq_mul_div]

private theorem boundedPriceJet_of_path {n : ℕ} {M : ℝ} (hT₀ : 0 ≤ T₀) (τ : Measure ℝ)
    (f : ℕ → C(Icc (0 : ℝ) T₀,BoundedContinuousFunction ℝ ℝ))
    (hM : 0 ≤ M) (hB : ∀ k ≤ n, ‖f k‖ ≤ M)
    (hD : ∀ k ≤ n, ∀ t, Differentiable ℝ (f k t : ℝ → ℝ))
    (hE : ∀ k ≤ n, ∀ t x, f (k+1) t x = deriv (f k t : ℝ → ℝ) x) :
    IsCIRBoundedPriceJet τ (fun k t x => f k (projIcc 0 T₀ hT₀ t) x) n M := by
  refine ⟨hM,?_,ae_of_all _ ?_,ae_of_all _ ?_⟩
  · intro k _
    have ht : Continuous (fun z : ℝ × ℝ => f k (projIcc 0 T₀ hT₀ z.1)) :=
      (f k).continuous.comp (continuous_projIcc.comp continuous_fst)
    exact (ht.eval continuous_snd).measurable
  · intro t k hk x
    let r := projIcc 0 T₀ hT₀ t
    rw [← Real.norm_eq_abs]
    exact ((f k r).norm_coe_le_norm x).trans (((f k).norm_coe_le_norm r).trans (hB k hk))
  · intro t k hk x
    rw [hE k hk.le]
    exact (hD k hk.le _ x).hasDerivAt

/-- The order s and s+1 budgets work for every time horizon and every time measure. -/
theorem exists_cirGaussianPriceJets (ha : 0 ≤ a) (hb : 1 ≤ b) (ν : ℝ) (s : ℕ) :
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ ∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (τ : Measure ℝ),
      IsCIRBoundedPriceJet τ (cirGaussianLogScoreJet ha hb hT₀) s Q ∧
      IsCIRBoundedPriceJet τ (cirGaussianCovarianceJet ha hb hT₀ ν) (s+1) C := by
  obtain ⟨Q,hQ,_,_,hp⟩ := exists_cirCompensatedGaussian_polynomialPathJet hb (MvPolynomial.X 1) (s+1)
  refine ⟨Q,|a/2/ν| * (1+Q),hQ,by positivity,?_⟩
  intro T₀ hT₀ τ
  have H := hp (T := T₀) ha
  have h : IsCIRBoundedPriceJet τ (cirGaussianLogScoreJet ha hb hT₀) (s+1) Q :=
    boundedPriceJet_of_path hT₀ τ _ hQ H.1 H.2.1 H.2.2.1
  exact ⟨h.truncate (Nat.le_succ s),isCIRBoundedPriceJet_priceValue (a/2/ν) h⟩

private theorem iteratedDeriv_of_diracJet {z : ℕ → ℝ → ℝ → ℝ} {n : ℕ} {t M : ℝ}
    (h : IsCIRBoundedPriceJet (Measure.dirac t) z n M)
    {f : ℝ → ℝ} (h₀ : ∀ x, z 0 t x = f x) : z n t = iteratedDeriv n f := by
  have hd := h.deriv
  rw [ae_dirac_eq,Filter.eventually_pure] at hd
  suffices ∀ d ≤ n, z d t = iteratedDeriv d f from this n le_rfl
  intro d
  induction d with
  | zero =>
    intro _
    rw [iteratedDeriv_zero]
    exact funext h₀
  | succ k ih =>
    intro hk
    rw [iteratedDeriv_succ,← ih (Nat.le_of_succ_le hk)]
    exact funext fun x => (hd k hk x).deriv.symm

/-- At every time in the interval, including time zero, each score coordinate
is the classical derivative of the logarithmic Gaussian price score. -/
theorem cirGaussianLogScoreJet_eq_iteratedDeriv (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (k : ℕ) (t : Icc (0 : ℝ) T₀) :
    cirGaussianLogScoreJet ha hb hT₀ k t =
      iteratedDeriv k (fun x => deriv (cirGaussianCompensatedPriceDensityAt a b t) x /
        cirGaussianCompensatedPriceDensityAt a b t x) := by
  obtain ⟨_,_,_,_,h⟩ := exists_cirGaussianPriceJets ha hb 1 k
  refine iteratedDeriv_of_diracJet (h hT₀ _).1 ?_
  intro x
  rw [cirGaussianLogScoreJet_zero,projIcc_val]

/-- Every covariance coordinate is the corresponding derivative of the same
physical coefficient used by the compensated evolution operator. -/
theorem cirGaussianCovarianceJet_eq_iteratedDeriv (ha : 0 < a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (hν : 0 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (k : ℕ) (t : Icc (0 : ℝ) T₀) :
    cirGaussianCovarianceJet ha.le hb hT₀ ν k t =
      iteratedDeriv k (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
        (cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate)) t : ℝ → ℝ) := by
  obtain ⟨_,_,_,_,h⟩ := exists_cirGaussianPriceJets ha.le hb ν k
  refine iteratedDeriv_of_diracJet ((h hT₀ _).2.truncate (Nat.le_succ k)) ?_
  intro x
  rw [cirGaussianCovarianceJet_zero ha hb hT₀ hν hr hξ,projIcc_val]

end DufetelleMath.MathematicalFinance
