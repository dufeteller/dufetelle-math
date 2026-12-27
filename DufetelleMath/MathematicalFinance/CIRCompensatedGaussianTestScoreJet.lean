/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPolynomialOrbits
import DufetelleMath.MathematicalFinance.CIRPriceBandScoreSmooth

/-! Uniform higher coefficient jets for the compensated test score. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace DufetelleMath.MathematicalFinance

/-- The compensated test score has bounded derivative paths of any finite order,
including the moving physical log-score and the static translated band score. -/
theorem exists_cirCompensatedGaussian_testScorePathJet {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
      ∀ {a T : ℝ} (ha : 0 ≤ a) (j : ℝ),
        ∃ B : ℕ → C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ),
          B 0 = cirGaussianCompensatedTestScorePath ha hb j ∧
          (∀ k ≤ n, ‖B k‖ ≤ B₀) ∧
          (∀ k ≤ n, ∀ t, Differentiable ℝ (B k t : ℝ → ℝ)) ∧
          (∀ k ≤ n, ∀ t x, B (k+1) t x = deriv (B k t : ℝ → ℝ) x) ∧
          (∀ k ≤ n, ∀ t x y, ‖B (k+1) t x-B (k+1) t y‖ ≤ K k*|x-y|) := by
  let p : MvPolynomial ℕ ℝ := MvPolynomial.X 1
  obtain ⟨M,hM,K,hK,hJet⟩ := exists_cirCompensatedGaussian_polynomialPathJet hb p n
  obtain ⟨S,hS,hScore⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le (n+2)
  refine ⟨M+S,add_nonneg hM hS,(fun k => K k+S),(fun k => add_nonneg (hK k) hS),?_⟩
  intro a T ha j
  let I := Icc (0 : ℝ) T
  let A := BoundedContinuousFunction ℝ ℝ
  let R (k : ℕ) := cirCompensatedGaussian_polynomialPath (T := T) ha hb
    ((cirRelativePriceJetDerivation : MvPolynomial ℕ ℝ → MvPolynomial ℕ ℝ)^[k] p)
  let σ := cirPriceBandScore j
  have hσ := contDiff_cirPriceBandScore j
  let ψ (k : ℕ) : A := if hk : k ≤ n+2 then BoundedContinuousFunction.mkOfBound
    ⟨iteratedDeriv k σ,hσ.continuous_iteratedDeriv k (by simp)⟩ (S+S) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (hScore k hk j x) (hScore k hk j y))) else 0
  let W (k : ℕ) : C(I,A) := ContinuousMap.const _ (ψ k)
  let B (k : ℕ) : C(I,A) := R k-W k
  have hW (k : ℕ) (hk : k ≤ n+2) (t : I) : (W k t : ℝ → ℝ) = iteratedDeriv k σ := by
    change (ψ k : ℝ → ℝ) = _
    simp only [ψ,dite_eq_left hk]
    rfl
  have hR := hJet (T := T) ha
  have hDerivative (k : ℕ) (hk : k ≤ n) (t : I) (x : ℝ) : HasDerivAt (B k t) (B (k+1) t x) x := by
    have hRd : HasDerivAt (R k t) (R (k+1) t x) x := by
      rw [hR.2.2.1 k hk t x]
      exact (hR.2.1 k hk t x).hasDerivAt
    have hWd : HasDerivAt (W k t) (W (k+1) t x) x := by
      rw [hW k (by omega) t,hW (k+1) (by omega) t,iteratedDeriv_succ]
      exact (hσ.differentiable_iteratedDeriv k (by simp) x).hasDerivAt
    exact hRd.sub hWd
  refine ⟨B,?_,?_,(fun k hk t x => (hDerivative k hk t x).differentiableAt),
    (fun k hk t x => (hDerivative k hk t x).deriv.symm),?_⟩
  · apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    change R 0 t x-(W 0 t : ℝ → ℝ) x = _
    rw [hW 0 (by omega) t,iteratedDeriv_zero,cirGaussianCompensatedTestScorePath_apply]
    change cirCompensatedGaussian_polynomialPath ha hb p t x-σ x = _
    rw [cirCompensatedGaussian_polynomialPath_apply]
    simp only [p,MvPolynomial.eval_X,σ]
  · intro k hk
    have hWb : ‖W k‖ ≤ S := (ContinuousMap.norm_le _ hS).mpr fun t =>
      (BoundedContinuousFunction.norm_le hS).mpr fun x => by
        change ‖(W k t : ℝ → ℝ) x‖ ≤ _
        rw [hW k (by omega) t]
        exact hScore k (by omega) j x
    change ‖R k-W k‖ ≤ M+S
    exact (norm_sub_le (R k) (W k)).trans (add_le_add (hR.1 k hk) hWb)
  · intro k hk t x y
    have hD (z : ℝ) : HasDerivAt (iteratedDeriv (k+1) σ) (iteratedDeriv (k+2) σ z) z := by
      have he : iteratedDeriv (k+2) σ = deriv (iteratedDeriv (k+1) σ) := iteratedDeriv_succ (n := k+1)
      rw [he]
      exact (hσ.differentiable_iteratedDeriv (k+1) (by simp) z).hasDerivAt
    have hWr : ‖W (k+1) t x-W (k+1) t y‖ ≤ S*|x-y| := by
      rw [hW (k+1) (by omega) t]
      have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := iteratedDeriv (k+1) σ) (f' := iteratedDeriv (k+2) σ) (x := y) (y := x)
        (fun z _ => (hD z).hasDerivWithinAt)
        (fun z _ => hScore (k+2) (by omega) j z) (mem_univ _) (mem_univ _)
      simpa only [Real.norm_eq_abs] using he
    change ‖(R (k+1) t x-W (k+1) t x)-(R (k+1) t y-W (k+1) t y)‖ ≤ _
    rw [show (R (k+1) t x-W (k+1) t x)-(R (k+1) t y-W (k+1) t y) =
      (R (k+1) t x-R (k+1) t y)-(W (k+1) t x-W (k+1) t y) by ring]
    exact ((norm_sub_le ..).trans (add_le_add (hR.2.2.2 k hk t x y) hWr)).trans_eq (add_mul ..).symm

end DufetelleMath.MathematicalFinance
