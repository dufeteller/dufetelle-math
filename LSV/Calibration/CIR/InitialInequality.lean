/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RegularizedTarget

/-!
# The starting inequality with constants common to all smooth price regularizations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
namespace Market
variable (D : Market) (P : Parameters) {a : Field} {A : V5.Elliptic a D.T}


open Sequence.Limit (WeakSolution)

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → smoothCompactTests}
  {K : ℝ≥0} {m : ℕ} {δ : ℝ}

def constantPart (μ : ProbabilityMeasure (ℝ × ℝ)) (K : ℝ≥0) (m : ℕ) (C α δ B : ℝ) :=
  C + 1 + D.offset P m +
  (∫ _ in Ioc (0:ℝ) D.T, D.plainConstant P K m C α δ) +
  D.mixedFactor P K δ*B +
  D.heatFactor P m α δ*(D.T*(1+WeakSolution.secondBudget P μ))

theorem fixed_bound (ha : D.H.SameBounds A) (K : ℝ≥0) (C α B : ℝ)
    (F : Sequence (D.withTarget A) P μ φ) (hm : F.m = m) (he : F.α = α)
    (hc : (∫ z, F.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) ≤ C) (hd : 0 < δ)
    (hb : (∫ s in Ioc (0:ℝ) D.T, s^m*Score.square F.Z.Q F.q.score s) ≤ B) :
    F.fixedCost K C δ ≤ C + 1 + D.offset P m +
      (∫ _ in Ioc (0:ℝ) D.T, D.plainConstant P K m C α δ) + D.mixedFactor P K δ*B := by
  rw [Sequence.fixedCost,hm,he,D.same_plain P ha,D.same_mixed P ha]
  exact add_le_add (add_le_add (add_le_add (add_le_add hc le_rfl) le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_left hb (D.mixedFactor_nonneg P K hd))

/-- The two constants in (10.1) are chosen before the target, the
moment rank sequence, the temporal score and the limit solution. -/
theorem initial_inequality (hr : D.Spatial K) (hm : 2 ≤ m)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) (C α : ℝ) :
    ∃ B > (0:ℝ), ∃ J > (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {φ : ℕ → smoothCompactTests}, V5.Tests.Core φ →
      ∀ (F : Sequence (D.withTarget A) P μ φ), F.U.mode = .plain → F.m = m → F.α = α →
        (∫ z, F.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) ≤ C → (∀ y > 0, F.B.drift y ≤ C) →
      ∀ {β : Field}, Score.TimeScore D.T F.Z.Q β → ∀ (h : F.Limit)
        {L : ProbabilityMeasure (LSV.Interval.Clock.Paths D.T)}, h.WeakSolution L →
      ∃ E : h.Gradients, E.N ≤ B + J*(∫ z, β z*log (Physical.mean h.p z) ∂F.paid) := by
  let δ := D.coercivity P / 4
  have hd : 0 < δ := div_pos (D.coercivity_pos P) (by norm_num)
  obtain ⟨M,hM⟩ := D.regularized_score m hm
  let R := D.constantPart P μ K m C α δ M
  refine ⟨1+|R+1|/δ,by positivity,1/δ,by positivity,?_⟩
  intro a A ha φ hφ F hw he hα hc hv β hβ h L W
  have hδ : 4*δ ≤ (D.withTarget A).coercivity P := by
    rw [D.same_coercivity P ha]
    unfold δ
    linarith
  obtain ⟨E,hE⟩ := h.signed_energy hw (D.withTarget_spatial hr) hd hδ hv hβ zero_lt_one
  have hf := D.fixed_bound P ha K C α M F he hα hc hd (hM A ha F.equation F.q)
  have hg := mul_le_mul_of_nonneg_left (W.cylinder_first hφ hi) (D.heatFactor_nonneg P m α hd)
  have hu : F.fixedCost K C δ + (D.withTarget A).heatFactor P F.m F.α δ*
      (∫ z, Physical.first h.p z ∂((D.withTarget A).model P).base) ≤ R := by
    rw [he,hα]
    exact add_le_add hf hg
  refine ⟨E,?_⟩
  unfold Sequence.Limit.signedTotal at hE
  rw [one_div,inv_mul_eq_div,add_assoc,← add_div,← sub_le_iff_le_add',le_div_iff₀ hd]
  linarith only [hE,hu,le_abs_self (R+1)]

end Market
end
end LSV.Calibration.CIR
