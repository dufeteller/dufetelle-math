/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! Smooth extensions of parameters on finite control segments. -/

open Filter Set Metric
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A smooth real parameter extension agrees with the control line on
an open neighborhood of the unit segment and remains inside a specified band. -/
theorem exists_smooth_control_line_extension {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (-ε) (1+ε)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, χ =ᶠ[𝓝 t] id := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/2+ε/2,1/2+ε,by positivity,by linarith⟩
  let χ := fun t : ℝ => b t*t
  refine ⟨χ,b.contDiff.mul contDiff_id,?_,?_⟩
  · intro t
    by_cases ht : dist t (1/2 : ℝ) < b.rOut
    · have ht' : |t-(1/2 : ℝ)| < 1/2+ε := by simpa only [Real.dist_eq,b] using ht
      have hLo : -ε ≤ t := by linarith only [(abs_lt.mp ht').1]
      have hHi : t ≤ 1+ε := by linarith only [(abs_lt.mp ht').2]
      have h₁ := mul_le_mul_of_nonneg_left hLo (b.nonneg' t)
      have h₂ := mul_le_mul_of_nonneg_left hHi (b.nonneg' t)
      have h₃ := mul_le_mul_of_nonpos_right (b.le_one (x := t)) (by linarith : -ε ≤ 0)
      have h₄ := mul_le_mul_of_nonneg_right (b.le_one (x := t)) (by positivity : 0 ≤ 1+ε)
      exact ⟨by dsimp only [χ]; linarith only [h₁,h₃],by dsimp only [χ]; linarith only [h₂,h₄]⟩
    · rw [show χ t = 0 by dsimp only [χ]; rw [b.zero_of_le_dist (le_of_not_gt ht),zero_mul]]
      exact ⟨by linarith,by linarith⟩
  · intro t ht
    have hIn : t ∈ ball (1/2 : ℝ) b.rIn := by
      change dist t (1/2 : ℝ) < 1/2+ε/2
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith only [ht.1,hε],by linarith only [ht.2,hε]⟩
    filter_upwards [b.eventuallyEq_one_of_mem_ball hIn] with s hs
    change b s*s = s
    rw [show b s = 1 from hs,one_mul]

end DufetelleMath.Analysis
