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

end
end DufetelleMath.Analysis
