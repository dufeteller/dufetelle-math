/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceGarding

/-! A common norm envelope for the stationary physical paths of Theorem 19.1. -/

open Set Filter MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The uniform price envelope of the stationary reference coefficients
is independent of the localization center and horizon. -/
theorem cirStationaryInitialPriceEnvelope {ν rate T : ℝ} (j : ℝ)
    {a b ξ r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hξ : 0 ≤ ξ) (hr : 0 ≤ r)
    (ρ : C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)) (hρ : ∀ t x, |ρ t x| ≤ r) :
    let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
    let A := ContinuousMap.const (Icc (0 : ℝ) T) A₀
    let d := cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceDriftPath (T := T) ha hb)
    let c := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
    let ℓ := cirBoundedPriceCoefficientPath j (cirStationaryOperatorPriceScorePath (T := T) hb j)
    let M := 1+a+((1/2+b)*a)+(b+1)+r*(Real.sqrt a*ξ*Real.sqrt (rate/ν))
    1 ≤ M ∧ ‖A‖ ≤ M ∧ ‖d‖ ≤ M ∧ ‖c‖ ≤ M ∧ ‖ℓ‖ ≤ M ∧
      ∀ t, ∀ᵐ x ∂volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j), a ≤ A t x := by
  intro A₀ A d c ℓ M
  let I := Icc (0 : ℝ) T
  let U := BoundedContinuousFunction ℝ ℝ
  let B := (1/2+b)*a
  let C := r*(Real.sqrt a*ξ*Real.sqrt (rate/ν))
  let L := b+1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hEnv : M = 1+a+B+L+C := rfl
  have hM : 1 ≤ M := by rw [hEnv]; linarith
  refine ⟨hM,?_,?_,?_,?_,?_⟩
  · apply (ContinuousMap.norm_le _ (zero_le_one.trans hM)).mpr
    intro t
    have h₀ : ‖(BoundedContinuousFunction.const ℝ a : U)‖ ≤ a :=
      (BoundedContinuousFunction.norm_le ha).mpr fun _ => by
        change |a| ≤ a
        exact (abs_of_nonneg ha).le
    have hA₀ : ‖A₀‖ ≤ a := by
      refine (((cirBoundedPriceCoefficient j).le_of_opNorm_le (norm_cirBoundedPriceCoefficient_le j) _).trans_eq
        (one_mul _)).trans h₀
    exact hA₀.trans (by rw [hEnv]; linarith)
  · refine (norm_cirBoundedPriceCoefficientPath_le j _).trans ?_
    have hd : ‖cirStationaryBoundedPriceDriftPath (T := T) ha hb‖ ≤ B := by
      apply (ContinuousMap.norm_le _ hB).mpr
      intro t
      apply (BoundedContinuousFunction.norm_le hB).mpr
      intro x
      change ‖cirStationaryPriceDrift a b x‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (abs_cirStationaryPriceDrift_add_deriv_le ha hb x)
    exact hd.trans (by rw [hEnv]; linarith)
  · refine (norm_cirBoundedPriceCoefficientPath_le j _).trans ?_
    have hc : ‖cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ‖ ≤ C := by
      apply (ContinuousMap.norm_le _ hC).mpr
      intro t
      apply (BoundedContinuousFunction.norm_le hC).mpr
      intro x
      change ‖(Real.sqrt a*ξ*Real.sqrt (rate/ν))*ρ t x‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt a*ξ*Real.sqrt (rate/ν)),Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hρ t x) (by positivity)).trans_eq (mul_comm _ _)
    exact hc.trans (by rw [hEnv]; linarith)
  · refine (norm_cirBoundedPriceCoefficientPath_le j _).trans ?_
    have hℓ : ‖cirStationaryOperatorPriceScorePath (T := T) hb j‖ ≤ L := by
      apply (ContinuousMap.norm_le _ hL).mpr
      intro t
      apply (BoundedContinuousFunction.norm_le hL).mpr
      intro x
      change |-cirStationaryPriceTestScore b j x| ≤ _
      rw [abs_neg]
      exact abs_cirStationaryPriceTestScore_le hb j x
    exact hℓ.trans (by rw [hEnv]; linarith)
  · intro t
    exact cirBoundedPriceCoefficient_lower j (BoundedContinuousFunction.const ℝ a) (fun _ => le_rfl)

end DufetelleMath.MathematicalFinance
