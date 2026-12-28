/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPricePathJetOrbits
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Smooth stationary price fields give physical Bochner translation jets. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

private noncomputable def boundedStaticPrice (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (M+M) (fun x y =>
    (dist_le_norm_add_norm (f x) (f y)).trans (add_le_add (hM x) (hM y)))

/-- The order-zero static coefficient class of a continuous bounded price field. -/
noncomputable def cirStaticPriceCoefficient (j : ℝ) (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : Lp ℝ ⊤ (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :=
  cirBoundedPriceCoefficient j (boundedStaticPrice f hf hM)

/-- A static price profile with bounded derivatives through order `n+2`
supplies all the physical translation estimates through order `n`. -/
theorem cirStaticPriceCoefficientBochner_priceJet {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (hT : 0 ≤ T)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ k ≤ n+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ M) :
    let τ := volume.restrict (Ioc 0 T)
    let f₀ := cirStaticPriceCoefficient j f hf.continuous
      (fun x => by simpa only [iteratedDeriv_zero] using hB 0 (Nat.zero_le _) x)
    let v := cirBochnerPriceCoefficientWeight hν hr j heavy hT (ContinuousMap.const (Icc (0 : ℝ) T) f₀)
    let orb := fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d v
    ContDiff ℝ n orb ∧ ∀ k ≤ n, ‖iteratedDeriv k orb 0‖ ≤ M := by
  intro τ f₀ v orb
  let I := Icc (0 : ℝ) T
  let A := BoundedContinuousFunction ℝ ℝ
  have hC (k : ℕ) : Continuous (iteratedDeriv k f) := ContDiff.continuous_iteratedDeriv' k (hf.of_le le_top)
  let C (k : ℕ) : A := if hk : k ≤ n+1 then boundedStaticPrice (iteratedDeriv k f) (hC k)
    (hB k (hk.trans (Nat.le_succ (n+1)))) else 0
  let b (k : ℕ) : C(I,A) := ContinuousMap.const _ (C k)
  have he (k : ℕ) (hk : k ≤ n+1) (t : I) : (b k t : ℝ → ℝ) = iteratedDeriv k f := by
    funext x
    change C k x = _
    simp only [C,dite_eq_left hk]
    rfl
  have hv (k : ℕ) (hk : k ≤ n) : ‖b k‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro t
    apply (BoundedContinuousFunction.norm_le hM).mpr
    intro x
    change ‖(b k t : ℝ → ℝ) x‖ ≤ M
    rw [he k (hk.trans (Nat.le_succ n)) t]
    exact hB k (hk.trans (by omega)) x
  have hD (k : ℕ) (hk : k ≤ n) (t : I) : Differentiable ℝ (b k t : ℝ → ℝ) := by
    rw [he k (hk.trans (Nat.le_succ n)) t]
    exact ContDiff.differentiable_iteratedDeriv' k (hf.of_le le_top)
  have hD' (k : ℕ) (hk : k ≤ n) (t : I) (x : ℝ) :
      b (k+1) t x = deriv (b k t : ℝ → ℝ) x := by
    change (b (k+1) t : ℝ → ℝ) x = _
    rw [he (k+1) (Nat.succ_le_succ hk) t,he k (hk.trans (Nat.le_succ n)) t,iteratedDeriv_succ]
  have hLip (k : ℕ) (hk : k ≤ n) (t : I) (x y : ℝ) :
      ‖b (k+1) t x-b (k+1) t y‖ ≤ M*|x-y| := by
    have hl : LipschitzWith ⟨M,hM⟩ (iteratedDeriv (k+1) f) := by
      apply lipschitzWith_of_nnnorm_deriv_le (ContDiff.differentiable_iteratedDeriv' (k+1) (hf.of_le le_top))
      intro z
      change ‖deriv (iteratedDeriv (k+1) f) z‖ ≤ M
      rw [← iteratedDeriv_succ]
      exact hB (k+1+1) (by omega) z
    change ‖(b (k+1) t : ℝ → ℝ) x-(b (k+1) t : ℝ → ℝ) y‖ ≤ _
    rw [he (k+1) (Nat.succ_le_succ hk) t]
    have hxy := hl.dist_le_mul x y
    change dist (iteratedDeriv (k+1) f x) (iteratedDeriv (k+1) f y) ≤ M*dist x y at hxy
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hxy
  obtain ⟨hOrbit,hDer⟩ := cirBochnerBoundedPriceCoefficientPath_priceJet hν hr j heavy hT b n hv
    (fun _ => M) (fun _ => hM) hD hD' hLip
  have hPath : cirBoundedPriceCoefficientPath j (b 0) = ContinuousMap.const I f₀ := by
    apply ContinuousMap.ext
    intro t
    apply congrArg (cirBoundedPriceCoefficient j)
    apply BoundedContinuousFunction.ext
    intro x
    change (b 0 t : ℝ → ℝ) x = f x
    rw [he 0 (Nat.zero_le _) t,iteratedDeriv_zero]
  exact ⟨by simpa only [hPath] using hOrbit,fun k hk => by simpa only [orb,v,hPath] using (hDer k hk).2⟩

end DufetelleMath.MathematicalFinance
