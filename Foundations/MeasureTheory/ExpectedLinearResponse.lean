/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Linearity of the expectation of an almost-sure linear response. -/

open MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A family that is linear almost surely for each pair of directions
has a linear expectation whenever it is integrable near zero. -/
theorem exists_expectedLinearMap_of_local_integrability
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (μ : Measure Ω) (R : E → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    (hLinear : ∀ k l (c : ℝ), R (k-c • l) =ᵐ[μ] fun ω => R k ω-c*R l ω)
    (hLocal : ∀ k, ‖k‖ < r → Integrable (R k) μ) :
    ∃ D : E →ₗ[ℝ] ℝ, (∀ k, Integrable (R k) μ) ∧ ∀ k, D k = ∫ ω,R k ω ∂μ := by
  have hI (k : E) : Integrable (R k) μ := by
    let s := r/(2*(1+‖k‖))
    have hs : 0 < s := div_pos hr (by positivity)
    have hSmall : ‖s • k‖ < r := by
      rw [norm_smul,Real.norm_of_nonneg hs.le]
      change r/(2*(1+‖k‖))*‖k‖ < r
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hr,norm_nonneg k,mul_nonneg hr.le (norm_nonneg k)])
    have hEq : (0 : E)-(-s⁻¹) • (s • k) = k := by
      rw [neg_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,sub_neg_eq_add,zero_add]
    have hInt := (hLocal 0 (by simpa using hr)).sub ((hLocal (s • k) hSmall).const_mul (-s⁻¹))
    have he := (hLinear 0 (s • k) (-s⁻¹)).symm
    rw [hEq] at he
    exact hInt.congr he
  let f := fun k => ∫ ω,R k ω ∂μ
  have hComb (k l : E) (c : ℝ) : f (k-c • l) = f k-c*f l := by
    dsimp only [f]
    rw [integral_congr_ae (hLinear k l c),integral_sub (hI k) ((hI l).const_mul c),integral_const_mul]
  have h0 : f 0 = 0 := by simpa only [one_smul,sub_self,one_mul] using hComb 0 0 1
  refine ⟨{toFun := f, map_add' := ?_, map_smul' := ?_},hI,fun _ => rfl⟩
  · intro k l
    have h := hComb k l (-1)
    simpa only [neg_smul,one_smul,sub_neg_eq_add,neg_mul,one_mul] using h
  · intro c k
    have h := hComb 0 k (-c)
    simpa only [h0,neg_smul,sub_neg_eq_add,zero_add,neg_mul,smul_eq_mul,RingHom.id_apply] using h

end DufetelleMath.MeasureTheory
