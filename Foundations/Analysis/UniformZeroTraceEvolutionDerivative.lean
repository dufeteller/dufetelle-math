/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformAffineEvolutionDerivative
import Foundations.Analysis.ZeroTraceSpatialClassNorm

/-! Uniform finite price jets of coefficient-class zero-trace evolutions. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {ι : Type*} {X : ι → Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]

local notation "τ" => fun (T : ι → ℝ) (j : ι) => volume.restrict (Ioc 0 (T j))
local notation "Y" => fun (j : ι) => X j →L[ℝ] ℝ
local notation "S" => fun (T : ι → ℝ) (j : ι) => (Lp (X j →L[ℝ] Y j) ⊤ (τ T j) : Type _)
local notation "B" => fun (T : ι → ℝ) (j : ι) => (Lp (Y j) 2 (τ T j) : Type _)
local notation "U" => fun (T : ι → ℝ) (j : ι) => (Lp (X j) 2 (τ T j) : Type _)
local notation "G" => fun (T : ι → ℝ) (J : ∀ j, X j →L[ℝ] Y j) (j : ι) => (zeroTraceTimeGraph (μ := τ T j) (J j) 0 : Type _)

/-- The uniform estimate for coefficient-class equations needs only the
common form jet, the forcing jet and the inverse estimate at the origin. -/
theorem exists_uniform_zeroTraceEvolutionOfClass_derivative_bounds
    (T : ι → ℝ) (J : ∀ j, X j →L[ℝ] Y j) (a : ∀ j, ℝ → S T j)
    (F : ∀ j, ℝ → B T j) (u : ∀ j, ℝ → G T J j)
    (n : ℕ) (data : ι → ℝ) (Aa Fa : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hAa : ∀ i, 0 ≤ Aa i) (hFa : ∀ i, 0 ≤ Fa i) (hData : ∀ j, 0 ≤ data j)
    (ha : ∀ j, ContDiff ℝ n (a j)) (hF : ∀ j, ContDiff ℝ n (F j)) (hu : ∀ j, ContDiff ℝ n (u j))
    (he : ∀ j t, zeroTraceEvolutionOfClass (J j) (a j t) (u j t) = F j t)
    (hInv : ∀ j x, ‖x‖ ≤ C*‖zeroTraceEvolutionOfClass (J j) (a j 0) x‖)
    (hab : ∀ j k, 0 < k → k ≤ n → ‖iteratedDeriv k (a j) 0‖ ≤ Aa k)
    (hFb : ∀ j k, k ≤ n → ‖iteratedDeriv k (F j) 0‖ ≤ Fa k*data j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j, ‖iteratedDeriv k (u j) 0‖ ≤ K*data j := by
  let D (j : ι) : G T J j →L[ℝ] B T j :=
    (ContinuousLinearMap.snd ℝ (U T j) (B T j)).comp (zeroTraceTimeGraph (μ := τ T j) (J j) 0).subtypeL
  let R (j : ι) : S T j →L[ℝ] G T J j →L[ℝ] B T j :=
    zeroTraceEvolutionSpatialClassMap (T := T j) (J j)
  have hR (j : ι) (x : S T j) : ‖R j x‖ ≤ ‖x‖ := norm_zeroTraceEvolutionSpatialClassMap_le (J j) x
  exact @exists_uniform_smoothAffineEvolution_derivative_bounds ι (G T J) (B T) (S T)
    (fun j => inferInstance) (fun j => inferInstance) (fun j => inferInstance) (fun j => inferInstance)
    (fun j => inferInstance) (fun j => inferInstance) D R a F u n data Aa Fa C hC hAa hFa hData
    ha hF hu hR he hInv hab hFb

end DufetelleMath.Analysis
