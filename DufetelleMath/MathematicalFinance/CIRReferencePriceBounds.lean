/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGaussianPriceJets
import DufetelleMath.MathematicalFinance.CIRPointwiseCovarianceJet
import DufetelleMath.MathematicalFinance.CIRStationaryPriceScoreJet
import DufetelleMath.MathematicalFinance.CIRBoundedMultiplier

/-! Bounded reference multipliers for the physical perturbed adjoint. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "Ω[" t "]" => (Icc (0 : ℝ) t × ℝ × ℝ)

/-- The reference score, covariance and classical covariance derivative
are bounded measurable functions on the closed interval and the whole plane. -/
def HasCIRReferencePriceBounds (T : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) : Prop :=
  IsCIRBoundedMultiplier (fun z : Ω[T] => q 0 z.1.val z.2.1) ∧
  IsCIRBoundedMultiplier (fun z : Ω[T] => c 0 z.1.val z.2.1) ∧
  IsCIRBoundedMultiplier (fun z : Ω[T] => deriv (c 0 z.1.val) z.2.1)

private theorem bounded_price_component (T : ℝ) {f : ℕ → ℝ → ℝ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ f n C) (k : ℕ) (hk : k ≤ n) :
    IsCIRBoundedMultiplier (fun z : Ω[T] => f k z.1.val z.2.1) := by
  refine ⟨((h volume).measurable k hk).comp
    (measurable_fst.subtype_val.prodMk measurable_snd.fst),C,(h volume).nonneg,?_⟩
  intro z
  have hb := (h (Measure.dirac z.1.val)).bound
  rw [ae_dirac_eq,Filter.eventually_pure] at hb
  exact (Real.norm_eq_abs _).trans_le (hb k hk z.2.1)

/-- Testing the jet identities with Dirac measures identifies the derivative
at every date, including both endpoints of the pricing interval. -/
theorem HasCIRReferencePriceBounds.of_jets (T : ℝ) {q c : ℕ → ℝ → ℝ → ℝ}
    {k n : ℕ} {Q C : ℝ}
    (hq : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ q k Q)
    (hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (n+1) C) :
    HasCIRReferencePriceBounds T q c := by
  refine ⟨bounded_price_component T hq 0 (Nat.zero_le _),
    bounded_price_component T hc 0 (Nat.zero_le _),?_⟩
  have he (t : ℝ) : deriv (c 0 t) = c 1 t := by
    have hd := (hc (Measure.dirac t)).deriv
    rw [ae_dirac_eq,Filter.eventually_pure] at hd
    exact funext fun x => (hd 0 (Nat.zero_lt_succ _) x).deriv
  simp_rw [he]
  exact bounded_price_component T hc 1 (Nat.succ_le_succ (Nat.zero_le n))

variable {a b T₀ : ℝ}

theorem cirCompensatedGaussian_referencePriceBounds (T : ℝ)
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀) (ν : ℝ) :
    HasCIRReferencePriceBounds T (cirGaussianLogScoreJet ha hb hT₀)
      (cirGaussianCovarianceJet ha hb hT₀ ν) := by
  obtain ⟨Q,C,_,_,h⟩ := exists_cirGaussianPriceJets ha hb ν 0
  exact HasCIRReferencePriceBounds.of_jets T (k := 0) (n := 0) (Q := Q) (C := C)
    (fun τ => (h hT₀ τ).1) (fun τ => (h hT₀ τ).2)

/-- The stationary case uses only pointwise time continuity of the correlation. -/
theorem cirPointwiseStationary_referencePriceBounds (T ν rate a ξ : ℝ)
    (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀) (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRReferencePriceBounds T (cirStationaryPriceScoreJet b)
      (cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ) :=
  HasCIRReferencePriceBounds.of_jets T (isCIRBoundedPriceJet_stationaryScore hb 0)
    (fun τ => isCIRBoundedPriceJet_pointwiseCovariance τ ν rate a ξ hT₀ ρ ht s hM hρ hρB)

end DufetelleMath.MathematicalFinance
