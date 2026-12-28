/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The dual of the bounded solution-to-observation operator. -/

namespace DufetelleMath.Analysis

noncomputable section

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear map from terminal observations to source adjoints. -/
def terminalTraceTransposition (L : X →L[ℝ] Y) (tr : X →L[ℝ] V) :
    (V →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Y V ℝ).flip (tr.comp L.inverse)

/-- The transposition identity uniquely specifies the adjoint. -/
theorem terminalTraceTransposition_spec (L : X →L[ℝ] Y) (hL : L.IsInvertible)
    (tr : X →L[ℝ] V) (Φ : V →L[ℝ] ℝ) :
    let adj := terminalTraceTransposition L tr Φ
    (∀ z, adj (L z) = Φ (tr z)) ∧
      (∀ other : Y →L[ℝ] ℝ, (∀ z, other (L z) = Φ (tr z)) → other = adj) ∧
      ‖adj‖ ≤ ‖Φ‖ * (‖tr‖ * ‖L.inverse‖) := by
  have pairs (z : X) : terminalTraceTransposition L tr Φ (L z) = Φ (tr z) := by
    change Φ (tr (L.inverse (L z))) = _
    rw [hL.inverse_apply_self]
  refine ⟨pairs, ?_, ?_⟩
  · intro other hother
    ext f
    obtain ⟨z,rfl⟩ := hL.surjective f
    exact (hother z).trans (pairs z).symm
  · change ‖Φ.comp (tr.comp L.inverse)‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- Exact change of an adjoint when both the terminal payoff and the generator change. -/
theorem terminalTraceTransposition_perturbation (L K : X →L[ℝ] Y) (hL : L.IsInvertible)
    (hK : K.IsInvertible) (tr : X →L[ℝ] V) (Φ Ψ : V →L[ℝ] ℝ) (z : X) :
    (terminalTraceTransposition K tr Ψ - terminalTraceTransposition L tr Φ) (L z) =
      (Ψ - Φ) (tr z) - terminalTraceTransposition K tr Ψ ((K - L) z) := by
  have a := (terminalTraceTransposition_spec L hL tr Φ).1 z
  have b := (terminalTraceTransposition_spec K hK tr Ψ).1 z
  simp only [sub_apply, map_sub, a, ← b]
  abel

/-- Conjugate the state and source spaces and transport the terminal payoff
by the associated trace map. The adjoint transports by the source map. -/
theorem terminalTraceTransposition_conjugate
    (L : X →L[ℝ] Y) (hL : L.IsInvertible) (tr : X →L[ℝ] V) (Φ : V →L[ℝ] ℝ)
    (A : X ≃L[ℝ] X) (B : Y ≃L[ℝ] Y) (C : V ≃L[ℝ] V)
    (htr : ∀ z, tr (A z) = C (tr z)) :
    let K := B.toContinuousLinearMap.comp (L.comp A.symm.toContinuousLinearMap)
    terminalTraceTransposition K tr (Φ.comp C.symm.toContinuousLinearMap) =
      (terminalTraceTransposition L tr Φ).comp B.symm.toContinuousLinearMap := by
  intro K
  obtain ⟨L₀,hL₀⟩ := hL
  let K₀ := (A.symm.trans L₀).trans B
  have hK : K.IsInvertible := ⟨K₀, by ext z; exact congrArg B (congrFun (congrArg DFunLike.coe hL₀) (A.symm z))⟩
  refine ((terminalTraceTransposition_spec K hK tr (Φ.comp C.symm.toContinuousLinearMap)).2.1 _ ?_).symm
  intro z
  change terminalTraceTransposition L tr Φ (B.symm (B (L (A.symm z)))) = Φ (C.symm (tr z))
  rw [B.symm_apply_apply, (terminalTraceTransposition_spec L ⟨L₀,hL₀⟩ tr Φ).1,
    ← A.apply_symm_apply z, htr, C.symm_apply_apply, A.symm_apply_apply]

/-- The operator norm version of the perturbation identity. This applies to
translated payoffs and generators once their increments are bounded. -/
theorem norm_terminalTraceTransposition_sub_le (L K : X →L[ℝ] Y)
    (hL : L.IsInvertible) (hK : K.IsInvertible) (tr : X →L[ℝ] V) (Φ Ψ : V →L[ℝ] ℝ) :
    let adj := terminalTraceTransposition K tr Ψ
    ‖adj - terminalTraceTransposition L tr Φ‖ ≤
      (‖Ψ - Φ‖ * ‖tr‖ + ‖adj‖ * ‖K - L‖) * ‖L.inverse‖ := by
  intro adj
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let z := L.inverse f
  have hLf : L z = f := hL.self_apply_inverse f
  calc
    ‖(adj - terminalTraceTransposition L tr Φ) f‖
      = ‖(Ψ - Φ) (tr z) - adj ((K - L) z)‖ := by
        rw [← hLf, terminalTraceTransposition_perturbation L K hL hK tr Φ Ψ z]
    _ ≤ ‖(Ψ - Φ) (tr z)‖ + ‖adj ((K - L) z)‖ := norm_sub_le _ _
    _ ≤ (‖Ψ - Φ‖ * ‖tr‖) * ‖z‖ + (‖adj‖ * ‖K - L‖) * ‖z‖ := by
      apply add_le_add
      · rw [mul_assoc]
        exact ((Ψ - Φ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (tr.le_opNorm _) (norm_nonneg _))
      · rw [mul_assoc]
        exact (adj.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((K - L).le_opNorm _) (norm_nonneg _))
    _ = (‖Ψ - Φ‖ * ‖tr‖ + ‖adj‖ * ‖K - L‖) * ‖z‖ := (add_mul _ _ _).symm
    _ ≤ (‖Ψ - Φ‖ * ‖tr‖ + ‖adj‖ * ‖K - L‖) * ‖L.inverse‖ * ‖f‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (L.inverse.le_opNorm f) (by positivity)

/-- A candidate state tangent certifies the price differential through
the residual of the marked system. The price discrepancy is exactly
the source adjoint applied to that residual. -/
theorem terminalTraceTransposition_price_residual_bound
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : X →L[ℝ] Y) (hJ : J.IsInvertible) (tr : X →L[ℝ] V) (Φ : V →L[ℝ] ℝ)
    (source : Y) (w : X) :
    let adj := terminalTraceTransposition J tr Φ
    adj source - Φ (tr w) = adj (source-J w) ∧
      |adj source - Φ (tr w)| ≤ ‖Φ.comp tr‖*‖J.inverse‖*‖source-J w‖ := by
  intro adj
  have hPair := (terminalTraceTransposition_spec J hJ tr Φ).1 w
  have hEq : adj source - Φ (tr w) = adj (source-J w) := by
    rw [map_sub,hPair]
  refine ⟨hEq,?_⟩
  rw [hEq,← Real.norm_eq_abs]
  change ‖(Φ.comp tr) (J.inverse (source-J w))‖ ≤ _
  refine ((Φ.comp tr).le_opNorm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (J.inverse.le_opNorm _) (norm_nonneg _)

end
end DufetelleMath.Analysis
