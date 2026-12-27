/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ObservedAffineBilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Sharp operator estimates for the odd part of a flux on the unit ball. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {X Z Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Odd part with respect to the perturbation, keeping the state fixed. -/
noncomputable def oddFluxPart (U : X → Z → Y) (x : X) (z : Z) :=
  (2 : ℝ)⁻¹ • (U x z - U (-x) z)

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] in
private theorem norm_oddFluxPart_on_unit_ball (U : X → Z → Y) {C R : ℝ}
    (h : ∀ x z, ‖x‖ ≤ 1 → ‖U x z‖ ≤ C*‖x‖*(R + ‖z‖))
    (x : X) (z : Z) (hx : ‖x‖ ≤ 1) :
    ‖oddFluxPart U x z‖ ≤ C*‖x‖*(R + ‖z‖) := by
  have hn := h (-x) z ((norm_neg x).trans_le hx)
  rw [norm_neg] at hn
  rw [oddFluxPart, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr zero_le_two),
    inv_mul_le_iff₀ zero_lt_two, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x z hx) hn)

/-- A unit-ball estimate suffices to bound the linear and bilinear parts separately
when the odd part is linear in the perturbation and affine in the state. -/
theorem exists_continuousAffineBilinear_of_oddFlux (U : X → Z → Y) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : ∀ x z, ‖x‖ ≤ 1 → ‖U x z‖ ≤ C*‖x‖*(R + ‖z‖))
    (h₁ : ∀ z, IsLinearMap ℝ (fun x => oddFluxPart U x z))
    (h₂ : ∀ x, IsLinearMap ℝ (fun z => oddFluxPart U x z - oddFluxPart U x 0)) :
    ∃ (L : X →L[ℝ] Y) (F : X →L[ℝ] Z →L[ℝ] Y),
      ‖L‖ ≤ C*R ∧ ‖F‖ ≤ C ∧ ∀ x z, L x + F x z = oddFluxPart U x z := by
  have hbound (x : X) (z : Z) : ‖oddFluxPart U x z‖ ≤ C*‖x‖*(R + ‖z‖) := by
    let A := (h₁ z).mk' (fun y => oddFluxPart U y z)
    have hc : 1 < ‖(2 : ℝ)‖ := by rw [Real.norm_of_nonneg zero_le_two]; exact one_lt_two
    rw [mul_right_comm C]
    refine A.bound_of_shell zero_lt_one hc (fun y _ hy => ?_) x
    exact (norm_oddFluxPart_on_unit_ball U h y z hy.le).trans_eq (mul_right_comm _ _ _)
  have lift := exists_continuousAffineBilinear_of_observations
    (ι := Unit) (W := fun _ => Y) (fun _ => id)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ he => he ())
    (fun _ => oddFluxPart U) (fun _ => h₁) (fun _ => h₂) hC hR
    (fun x z => ⟨oddFluxPart U x z, hbound x z, fun _ => rfl⟩)
  obtain ⟨L, F, hL, hF, he⟩ := lift
  exact ⟨L, F, hL, hF, fun x z => he x z ()⟩

end DufetelleMath.Analysis
