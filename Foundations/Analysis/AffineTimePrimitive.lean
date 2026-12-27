/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePrimitiveLp

/-! The Bochner primitive relation with prescribed initial value. -/

open MeasureTheory intervalIntegral

namespace DufetelleMath.Analysis

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- Adding a zero-trace trajectory to an affine Bochner primitive
preserves the affine initial value. -/
theorem affinePrimitive_add_zeroTrace (J : H →L[ℝ] E) (a : ℝ)
    (p : Lp H 2 μ) (p₀ : E) (pRate : Lp E 2 μ) (u : zeroTraceTimeGraph (μ := μ) J a)
    (hp : ∀ᵐ t ∂μ, J (p t) = p₀ + ∫ r in a..t, pRate r ∂μ) :
    ∀ᵐ t ∂μ, J ((p + u.val.1 : Lp H 2 μ) t) =
      p₀ + ∫ r in a..t, (pRate + u.val.2 : Lp E 2 μ) r ∂μ := by
  have hu := (mem_zeroTraceTimeGraph J a u.val.1 u.val.2).mp u.prop
  have hv := Lp.coeFn_add pRate u.val.2
  have i₁ := (Lp.memLp pRate).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have i₂ := (Lp.memLp u.val.2).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  filter_upwards [hp,hu,Lp.coeFn_add p u.val.1] with t hp' hu' he
  rw [he, Pi.add_apply, map_add, hp', hu', integral_congr_ae_restrict (ae_restrict_of_ae hv)]
  change (p₀ + ∫ r in a..t, pRate r ∂μ) + (∫ r in a..t, u.val.2 r ∂μ) =
    p₀ + ∫ r in a..t, (pRate r + u.val.2 r) ∂μ
  rw [integral_add i₁.intervalIntegrable i₂.intervalIntegrable, add_assoc]

end DufetelleMath.Analysis
