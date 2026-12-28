/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeSpatialGarding

/-! Continuation between two time-space operators sharing a Gårding estimate. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

theorem exists_equiv_of_uniform_segment_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A B : E →L[ℝ] F) (h₀ : A.IsInvertible) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ ≤ K*‖((1-s) • A + s • B) u‖) :
    ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = B ∧ ∀ f, ‖e.symm f‖ ≤ K*‖f‖ := by
  let P (s : ℝ) := (1-s) • A + s • B
  have hc : Continuous P :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have he : P 0 = A := by simp [P]
  have hi : P 1 = B := by simp [P]
  have h := isInvertible_of_uniform_path_bound P hc (he.symm ▸ h₀) hK hb
  rw [hi] at h
  obtain ⟨e,he'⟩ := h
  refine ⟨e,he',fun f => ?_⟩
  have hfinal : ‖e.symm f‖ ≤ K*‖P 1 (e.symm f)‖ := hb 1 ⟨zero_le_one,le_rfl⟩ _
  rw [hi,← he'] at hfinal
  change ‖e.symm f‖ ≤ K*‖e (e.symm f)‖ at hfinal
  rwa [e.apply_symm_apply] at hfinal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {T : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "X" => (Lp V 2 τ)
local notation "Z" => (Lp Y 2 τ)

omit [CompleteSpace V] in
theorem timeSpatialEvolution_segment (J : V →L[ℝ] Y) (A B : X →L[ℝ] Z) (s : ℝ) :
    (1-s) • timeSpatialEvolution J A + s • timeSpatialEvolution J B =
    timeSpatialEvolution J ((1-s) • A + s • B) := by
  ext u : 1
  change (1-s) • (u.val.2 + A u.val.1) + s • (u.val.2 + B u.val.1) =
    u.val.2 + ((1-s) • A u.val.1 + s • B u.val.1)
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul]

theorem exists_timeSpatialEvolutionEquiv_of_start (J : V →L[ℝ] Y)
    (hSymm : ∀ x y, J x y = J y x) (hPos : ∀ x, 0 ≤ J x x)
    (A B : X →L[ℝ] Z) {κ k C : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hA : HasTimeSpatialGarding J A κ k C) (hB : HasTimeSpatialGarding J B κ k C)
    (h₀ : (timeSpatialEvolution J A).IsInvertible) :
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Z,
      E.toContinuousLinearMap = timeSpatialEvolution J B ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+C*Real.exp (k*T)/κ)*‖F‖ := by
  let G := zeroTraceTimeGraph (μ := τ) J 0
  let _ : CompleteSpace G := completeSpace_zeroTraceTimeGraph J 0
  have hK : 0 ≤ max (Real.exp (k*T)/κ) (1+C*Real.exp (k*T)/κ) :=
    le_trans (div_nonneg (Real.exp_pos _).le hκ.le) (le_max_left _ _)
  refine exists_equiv_of_uniform_segment_bound (timeSpatialEvolution J A)
    (timeSpatialEvolution J B) h₀ hK ?_
  intro s hs u
  rw [timeSpatialEvolution_segment]
  exact (hA.convex hB s hs).graph_bound hSymm hPos hκ hk hC u

end DufetelleMath.Analysis
