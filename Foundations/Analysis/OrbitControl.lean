/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DiagonalOrbitEquivalence

/-! Initial restrictions at the terminal date and the full interval
inverse norm. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.Analysis

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ} (hT : 0 ≤ T)
    (J : V →L[ℝ] Y) (A : Icc (0:ℝ) T → V →L[ℝ] Y)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "Z" => (Lp Y 2 τ)

theorem initialIntervalLpRestriction_end (f : Z) :
    initialIntervalLpRestriction Y (le_refl T) f = f :=
  Lp.ext (initialIntervalLpRestriction_ae (le_refl T) f)

theorem zeroTraceInitialIntervalRestriction_end (g : G) :
    zeroTraceInitialIntervalRestriction (le_refl T) J g = g :=
  Subtype.ext (Prod.ext (initialIntervalLpRestriction_end g.val.1)
    (initialIntervalLpRestriction_end g.val.2))

theorem hasBoundedOrbitInverse_of_uniform {K : ℝ}
    (h : HasUniformOrbitInverse hT J A K) : HasBoundedOrbitInverse hT J A |K| := by
  obtain ⟨E,he,hb⟩ := h
  refine ⟨E,he,ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) ?_⟩
  intro f
  have hn := hb hT le_rfl f
  rw [zeroTraceInitialIntervalRestriction_end,initialIntervalLpRestriction_end] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg f))

theorem hasBoundedOrbitInverse_of_pointwise {K : ℝ}
    (h : ∃ E : G ≃L[ℝ] Z, IsOrbitEvolution hT J A E ∧
      ∀ f, ‖E.symm f‖ ≤ K * ‖f‖) : HasBoundedOrbitInverse hT J A |K| := by
  obtain ⟨E,he,hb⟩ := h
  exact ⟨E,he,ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    fun f => (hb f).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg f))⟩

end DufetelleMath.Analysis
