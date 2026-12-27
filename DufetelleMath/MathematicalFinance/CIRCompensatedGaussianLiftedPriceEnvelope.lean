/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGardingInputs
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceEnvelope

/-! A common envelope for the lifted compensated physical coefficients. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical coefficient lifts have a common bound in every price center and horizon. -/
theorem exists_cirCompensatedGaussianLiftedPriceEnvelope {b ν ξ rate : ℝ} (hb : 1 ≤ b)
    (hν : 1 < ν) (hξ : 0 < ξ) (hr : 0 < rate) :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ 1 ≤ M ∧ ∀ {a T : ℝ} (ha : 0 < a), a ≤ a₀ → ∀ j : ℝ,
      let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
      let D := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedDriftPath (T := T) ha.le hb)
      let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate)
      let C := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
      let L := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j)
      let Q := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedReactionPath (T := T) ha.le hb)
      ‖ContinuousMap.const (Icc (0 : ℝ) T) A₀‖ ≤ M ∧ ‖D‖ ≤ M ∧ ‖C‖ ≤ M ∧ ‖L‖ ≤ M ∧ ‖Q‖ ≤ M ∧
        ∀ᵐ x ∂(volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)), a ≤ A₀ x := by
  obtain ⟨a₀,D₀,R₀,Q₀,ha₀,ha₀₁,hD₀,hR₀,hQ₀,hCap,hInputs⟩ :=
    exists_cirCompensatedGaussianGardingInputs hb hν hξ hr
  let B := ξ*Real.sqrt (rate/ν)
  let M := 2+D₀+B+(b+1)+Q₀
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  refine ⟨a₀,M,ha₀,hM,?_⟩
  intro a T ha ha₁ j A₀ D ρ C L Q
  let I := Icc (0 : ℝ) T
  let A := BoundedContinuousFunction ℝ ℝ
  have haB : a ≤ 1 := ha₁.trans ha₀₁
  have hN (f : C(I,A)) {U : ℝ} (hU : 0 ≤ U) (hf : ∀ t x, ‖f t x‖ ≤ U) :
      ‖cirBoundedPriceCoefficientPath j f‖ ≤ U :=
    (norm_cirBoundedPriceCoefficientPath_le j f).trans ((ContinuousMap.norm_le _ hU).mpr
      fun t => (BoundedContinuousFunction.norm_le hU).mpr (hf t))
  have hA : ‖ContinuousMap.const I A₀‖ ≤ a := by
    apply (ContinuousMap.norm_le _ ha.le).mpr
    intro t
    have h₀ : ‖(BoundedContinuousFunction.const ℝ a : A)‖ ≤ a :=
      (BoundedContinuousFunction.norm_le ha.le).mpr fun _ => by
        change |a| ≤ a
        exact (abs_of_nonneg ha.le).le
    exact (((cirBoundedPriceCoefficient j).le_of_opNorm_le (norm_cirBoundedPriceCoefficient_le j) _).trans_eq
      (one_mul _)).trans h₀
  have hD (t : I) (x : ℝ) : ‖cirGaussianCompensatedDriftPath ha.le hb t x‖ ≤ D₀ := by
    have hh := (hInputs ha ha₁ t x j).1
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans hh).trans (mul_le_of_le_one_right hD₀ haB)
  have hC (t : I) (x : ℝ) :
      ‖cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ t x‖ ≤ B := by
    have hFactor : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr haB
    have hρ : ‖ρ t x‖ ≤ 1 := (hInputs ha ha₁ t x j).2.1.trans (by norm_num)
    change ‖(Real.sqrt a*ξ*Real.sqrt (rate/ν))*ρ t x‖ ≤ B
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt a*ξ*Real.sqrt (rate/ν))]
    calc
      _ ≤ (Real.sqrt a*ξ*Real.sqrt (rate/ν))*1 := mul_le_mul_of_nonneg_left hρ (by positivity)
      _ ≤ B := by dsimp only [B]; rw [mul_one,mul_assoc]; exact mul_le_of_le_one_left hB hFactor
  have hL (t : I) (x : ℝ) : ‖cirGaussianCompensatedOperatorPriceScorePath ha.le hb j t x‖ ≤ b+1 :=
    (hInputs ha ha₁ t x j).2.2.2.1
  have hQ (t : I) (x : ℝ) : ‖cirGaussianCompensatedReactionPath ha.le hb t x‖ ≤ Q₀ :=
    (hInputs ha ha₁ t x j).2.2.2.2
  refine ⟨hA.trans (by dsimp only [M]; linarith), (hN _ hD₀ hD).trans (by dsimp only [M]; linarith),
    (hN _ hB hC).trans (by dsimp only [M]; linarith), (hN _ (by positivity) hL).trans (by dsimp only [M]; linarith),
    (hN _ hQ₀ hQ).trans (by dsimp only [M]; linarith),?_⟩
  exact cirBoundedPriceCoefficient_lower j (BoundedContinuousFunction.const ℝ a) (fun _ => le_rfl)

end DufetelleMath.MathematicalFinance
