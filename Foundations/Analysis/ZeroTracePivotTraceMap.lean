/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotContinuity
import Mathlib.Topology.ContinuousMap.Compact

/-! The bounded linear Hilbert pivot trace on the zero-trace Bochner graph. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.Analysis

universe u v

variable {V : Type u} {H : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)

local notation "G" => zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) (hilbertPivotMass S) 0
local notation "Path" => C(Icc (0 : ℝ) T,H)

/-- The unique continuous pivot representative is a bounded linear map
of the state and its dual derivative in the zero-trace graph. -/
noncomputable def zeroTracePivotTrace : G →L[ℝ] Path := by
  let c (u : G) := (exists_continuousPivotTrace_of_zeroTraceTimeGraph hT S u).choose
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hc₀ (u : G) : c u t₀ = 0 := (exists_continuousPivotTrace_of_zeroTraceTimeGraph hT S u).choose_spec.1
  have hc₁ (u : G) : (c u,u.val.1) ∈ timeContinuousImageGraph hT S :=
    (exists_continuousPivotTrace_of_zeroTraceTimeGraph hT S u).choose_spec.2.1
  have hc₂ (u : G) (t : Icc (0 : ℝ) T) : ‖c u t‖^2 ≤ 2*‖u.val.1‖*‖u.val.2‖ :=
    (exists_continuousPivotTrace_of_zeroTraceTimeGraph hT S u).choose_spec.2.2 t
  let L : G →ₗ[ℝ] Path :=
    { toFun := c
      map_add' u v := by
        have h₀ : (c u+c v) t₀ = 0 := by
          change c u t₀+c v t₀ = 0
          rw [hc₀,hc₀,add_zero]
        have h₁ : (c u+c v,(u+v).val.1) ∈ timeContinuousImageGraph hT S := by
          change (c u,u.val.1)+(c v,v.val.1) ∈ timeContinuousImageGraph hT S
          exact (timeContinuousImageGraph hT S).add_mem (hc₁ u) (hc₁ v)
        exact continuousPivotTrace_unique hT S _ _ _ (hc₀ _) h₀ (hc₁ _) h₁
      map_smul' a u := by
        have h₀ : (a • c u) t₀ = 0 := by
          change a • c u t₀ = 0
          rw [hc₀,smul_zero]
        have h₁ : (a • c u,(a • u).val.1) ∈ timeContinuousImageGraph hT S := by
          change a • (c u,u.val.1) ∈ timeContinuousImageGraph hT S
          exact (timeContinuousImageGraph hT S).smul_mem a (hc₁ u)
        exact continuousPivotTrace_unique hT S _ _ _ (hc₀ _) h₀ (hc₁ _) h₁ }
  refine L.mkContinuous (Real.sqrt 2) fun u => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).2
  intro t
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  change ‖c u t‖^2 ≤ _
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply (hc₂ u t).trans
  have h₀ : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
  have h₁ : ‖u.val.2‖ ≤ ‖u‖ := le_max_right _ _
  have h := mul_le_mul h₀ h₁ (norm_nonneg _) (norm_nonneg u)
  nlinarith only [h]

/-- The constructed trace realizes the original Bochner state and has
zero initial value. -/
theorem zeroTracePivotTrace_spec (u : G) :
    zeroTracePivotTrace hT S u ⟨0,le_rfl,hT⟩ = 0 ∧
      (zeroTracePivotTrace hT S u,u.val.1) ∈ timeContinuousImageGraph hT S ∧
      ∀ t, ‖zeroTracePivotTrace hT S u t‖^2 ≤ 2*‖u.val.1‖*‖u.val.2‖ :=
  (exists_continuousPivotTrace_of_zeroTraceTimeGraph hT S u).choose_spec

/-- The sup norm of the pivot path is bounded by `√2` times the graph norm. -/
theorem norm_zeroTracePivotTrace_le : ‖zeroTracePivotTrace hT S‖ ≤ Real.sqrt 2 := by
  unfold zeroTracePivotTrace
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end DufetelleMath.Analysis
